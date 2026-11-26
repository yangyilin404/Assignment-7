
#include "SSEHeader.h"
#include "Util/Options.h"

#include <cassert>
#include <sstream>
#include <string>
#include <vector>
#include <set>

using namespace SVF;
using namespace SVFUtil;
using namespace llvm;
using namespace z3;

// ============================================================
// 1. Context-sensitive ICFG path exploration
// ============================================================

void SSE::reachability(const ICFGEdge* curEdge,
                       const ICFGNode* snk)
{
    const ICFGNode* node = curEdge->getDstNode();

    ICFGEdgeStackPair state(curEdge, callstack);

    // Visit an edge at most once in a given calling context.
    if (visited.find(state) != visited.end())
        return;

    visited.insert(state);
    path.push_back(curEdge);

    if (node == snk)
    {
        collectAndTranslatePath();
    }
    else
    {
        for (const ICFGEdge* next : node->getOutEdges())
        {
            if (const CallCFGEdge* call =
                    SVFUtil::dyn_cast<CallCFGEdge>(next))
            {
                const ICFGNode* site = call->getCallSite();

                // Bound recursive calls by refusing to revisit
                // the same call site in the active stack.
                bool recursive = false;

                for (const ICFGNode* frame : callstack)
                {
                    if (frame == site)
                    {
                        recursive = true;
                        break;
                    }
                }

                if (recursive)
                    continue;

                callstack.push_back(site);
                reachability(next, snk);
                callstack.pop_back();
            }
            else if (const RetCFGEdge* ret =
                         SVFUtil::dyn_cast<RetCFGEdge>(next))
            {
                if (callstack.empty())
                    continue;

                if (callstack.back() != ret->getCallSite())
                    continue;

                const ICFGNode* saved = callstack.back();
                callstack.pop_back();

                reachability(next, snk);

                callstack.push_back(saved);
            }
            else
            {
                reachability(next, snk);
            }
        }
    }

    path.pop_back();
    visited.erase(state);
}

// ============================================================
// 2. Collect, translate and verify one execution path
// ============================================================

void SSE::collectAndTranslatePath()
{
    if (path.empty())
        return;

    std::ostringstream stream;

    for (const ICFGEdge* edge : path)
    {
        stream << edge->getDstNode()->getId();

        if (SVFUtil::isa<CallCFGEdge>(edge))
            stream << "C";
        else if (SVFUtil::isa<RetCFGEdge>(edge))
            stream << "R";
        else
            stream << "I";

        stream << "->";
    }

    const std::string pathName = stream.str();

    if (!paths.insert(pathName).second)
        return;

    // Every path must start with independent constraints
    // and an independent symbolic memory state.
    resetSolver();
    z3Mgr->resetZ3ExprMap();

    std::vector<const ICFGEdge*> currentPath = path;

    bool feasible = translatePath(currentPath);

    if (feasible && getSolver().check() == z3::sat)
    {
        const ICFGNode* sink =
            currentPath.back()->getDstNode();

        assertchecking(sink);
    }

    resetSolver();
    z3Mgr->resetZ3ExprMap();
}

// ============================================================
// 3. Function call: actual arguments -> formal arguments
// ============================================================

void SSE::handleCall(const CallCFGEdge* callEdge)
{
    std::vector<expr> actualValues;

    // Expressions are evaluated in the caller's context.
    for (const CallPE* pe : callEdge->getCallPEs())
    {
        actualValues.push_back(
            getZ3Expr(pe->getRHSVarID())
        );
    }

    // Switch to the callee's context.
    pushCallingCtx(callEdge->getCallSite());

    size_t index = 0;

    for (const CallPE* pe : callEdge->getCallPEs())
    {
        expr formal = getZ3Expr(pe->getLHSVarID());

        addToSolver(formal == actualValues[index]);

        ++index;
    }
}

// ============================================================
// 4. Function return: callee result -> caller result
// ============================================================

void SSE::handleRet(const RetCFGEdge* retEdge)
{
    const RetPE* retPE = retEdge->getRetPE();

    if (retPE != nullptr)
    {
        // Read the return value in the callee context.
        expr returned = getZ3Expr(retPE->getRHSVarID());

        popCallingCtx();

        // Assign to the receiver in the caller context.
        expr receiver = getZ3Expr(retPE->getLHSVarID());

        addToSolver(receiver == returned);
    }
    else
    {
        popCallingCtx();
    }
}

// ============================================================
// 5. Conditional CFG edges
// ============================================================

bool SSE::handleBranch(const IntraCFGEdge* edge)
{
    if (edge->getCondition() == nullptr)
        return true;

    expr condition =
        getZ3Expr(edge->getCondition()->getId());

    expr expected =
    getCtx().int_val(
        static_cast<int64_t>(edge->getSuccessorCondValue())
    );

    addToSolver(condition == expected);

    return getSolver().check() == z3::sat;
}

// ============================================================
// 6. Translate individual SVF statements
// ============================================================

bool SSE::handleNonBranch(const IntraCFGEdge* edge)
{
    const ICFGNode* dstNode = edge->getDstNode();
    const ICFGNode* srcNode = edge->getSrcNode();

    for (const SVFStmt* stmt : dstNode->getSVFStmts())
    {
        // ----------------------------------------------------
        // AddrStmt: p = &object
        // ----------------------------------------------------
        if (const AddrStmt* addr =
                SVFUtil::dyn_cast<AddrStmt>(stmt))
        {
            expr dst = getZ3Expr(addr->getLHSVarID());
            expr address = getMemObjAddress(addr->getRHSVarID());

            addToSolver(dst == address);
        }

        // ----------------------------------------------------
        // CopyStmt: dst = src
        // ----------------------------------------------------
        else if (const CopyStmt* copy =
                     SVFUtil::dyn_cast<CopyStmt>(stmt))
        {
            expr dst = getZ3Expr(copy->getLHSVarID());
            expr src = getZ3Expr(copy->getRHSVarID());

            addToSolver(dst == src);
        }

        // ----------------------------------------------------
        // LoadStmt: dst = *src
        // ----------------------------------------------------
        else if (const LoadStmt* load =
                     SVFUtil::dyn_cast<LoadStmt>(stmt))
        {
            expr pointer = getZ3Expr(load->getRHSVarID());
            expr result = getZ3Expr(load->getLHSVarID());

            expr value = z3Mgr->loadValue(pointer);

            addToSolver(result == value);
        }

        // ----------------------------------------------------
        // StoreStmt: *dst = src
        // ----------------------------------------------------
        else if (const StoreStmt* store =
                     SVFUtil::dyn_cast<StoreStmt>(stmt))
        {
            expr pointer = getZ3Expr(store->getLHSVarID());
            expr value = getZ3Expr(store->getRHSVarID());

            z3Mgr->storeValue(pointer, value);
        }

        // ----------------------------------------------------
        // GepStmt: field or array element address
        // ----------------------------------------------------
        else if (const GepStmt* gep =
                     SVFUtil::dyn_cast<GepStmt>(stmt))
        {
            expr base = getZ3Expr(gep->getRHSVarID());
            expr dst = getZ3Expr(gep->getLHSVarID());

            s32_t offset =
                z3Mgr->getGepOffset(gep, callingCtx);

            expr address =
                z3Mgr->getGepObjAddress(
                    base,
                    static_cast<u32_t>(offset)
                );

            addToSolver(dst == address);
        }

        // ----------------------------------------------------
        // CmpStmt: integer comparisons
        // ----------------------------------------------------
        else if (const CmpStmt* cmp =
                     SVFUtil::dyn_cast<CmpStmt>(stmt))
        {
            expr lhs = getZ3Expr(cmp->getOpVarID(0));
            expr rhs = getZ3Expr(cmp->getOpVarID(1));
            expr result = getZ3Expr(cmp->getResID());

            expr condition = getCtx().bool_val(false);

            switch (cmp->getPredicate())
            {
                case CmpStmt::ICMP_EQ:
                    condition = (lhs == rhs);
                    break;

                case CmpStmt::ICMP_NE:
                    condition = (lhs != rhs);
                    break;

                case CmpStmt::ICMP_SGT:
                case CmpStmt::ICMP_UGT:
                    condition = (lhs > rhs);
                    break;

                case CmpStmt::ICMP_SGE:
                case CmpStmt::ICMP_UGE:
                    condition = (lhs >= rhs);
                    break;

                case CmpStmt::ICMP_SLT:
                case CmpStmt::ICMP_ULT:
                    condition = (lhs < rhs);
                    break;

                case CmpStmt::ICMP_SLE:
                case CmpStmt::ICMP_ULE:
                    condition = (lhs <= rhs);
                    break;

                default:
                    assert(false &&
                           "Unsupported comparison predicate");
            }

            addToSolver(
                result == ite(
                    condition,
                    getCtx().int_val(1),
                    getCtx().int_val(0)
                )
            );
        }

        // ----------------------------------------------------
        // BinaryOPStmt: arithmetic and bitwise operations
        // ----------------------------------------------------
        else if (const BinaryOPStmt* binary =
                     SVFUtil::dyn_cast<BinaryOPStmt>(stmt))
        {
            expr lhs = getZ3Expr(binary->getOpVarID(0));
            expr rhs = getZ3Expr(binary->getOpVarID(1));
            expr result = getZ3Expr(binary->getResID());

            switch (binary->getOpcode())
            {
                case BinaryOperator::Add:
                    addToSolver(result == lhs + rhs);
                    break;

                case BinaryOperator::Sub:
                    addToSolver(result == lhs - rhs);
                    break;

                case BinaryOperator::Mul:
                    addToSolver(result == lhs * rhs);
                    break;

                case BinaryOperator::SDiv:
                    addToSolver(result == lhs / rhs);
                    break;

                case BinaryOperator::SRem:
                    addToSolver(result == lhs % rhs);
                    break;

                case BinaryOperator::Xor:
                    addToSolver(
                        result == bv2int(
                            int2bv(32, lhs) ^ int2bv(32, rhs),
                            true
                        )
                    );
                    break;

                case BinaryOperator::And:
                    addToSolver(
                        result == bv2int(
                            int2bv(32, lhs) & int2bv(32, rhs),
                            true
                        )
                    );
                    break;

                case BinaryOperator::Or:
                    addToSolver(
                        result == bv2int(
                            int2bv(32, lhs) | int2bv(32, rhs),
                            true
                        )
                    );
                    break;

                case BinaryOperator::AShr:
                    addToSolver(
                        result == bv2int(
                            ashr(
                                int2bv(32, lhs),
                                int2bv(32, rhs)
                            ),
                            true
                        )
                    );
                    break;

                case BinaryOperator::Shl:
                    addToSolver(
                        result == bv2int(
                            shl(
                                int2bv(32, lhs),
                                int2bv(32, rhs)
                            ),
                            true
                        )
                    );
                    break;

                default:
                    assert(false &&
                           "Unsupported binary operation");
            }
        }

        // ----------------------------------------------------
        // BranchStmt: handled by handleBranch()
        // ----------------------------------------------------
        else if (SVFUtil::isa<BranchStmt>(stmt))
        {
            continue;
        }

        // ----------------------------------------------------
        // SelectStmt: result = condition ? true : false
        // ----------------------------------------------------
        else if (const SelectStmt* select =
                     SVFUtil::dyn_cast<SelectStmt>(stmt))
        {
            expr result = getZ3Expr(select->getResID());

            expr trueValue =
                getZ3Expr(select->getTrueValue()->getId());

            expr falseValue =
                getZ3Expr(select->getFalseValue()->getId());

            expr condition =
                getZ3Expr(select->getCondition()->getId());

            addToSolver(
                result == ite(
                    condition != getCtx().int_val(0),
                    trueValue,
                    falseValue
                )
            );
        }

        // ----------------------------------------------------
        // PhiStmt: select the incoming predecessor value
        // ----------------------------------------------------
        else if (const PhiStmt* phi =
                     SVFUtil::dyn_cast<PhiStmt>(stmt))
        {
            expr result = getZ3Expr(phi->getResID());

            bool found = false;

            for (u32_t i = 0; i < phi->getOpVarNum(); ++i)
            {
                const ICFGNode* incoming =
                    phi->getOpICFGNode(i);

                if (srcNode == nullptr ||
                    srcNode->getBB() == nullptr ||
                    incoming->getBB() == nullptr)
                    continue;

                if (srcNode->getFun()->postDominate(
                        srcNode->getBB(),
                        incoming->getBB()))
                {
                    expr value =
                        getZ3Expr(phi->getOpVar(i)->getId());

                    addToSolver(result == value);
                    found = true;
                    break;
                }
            }

            assert(found &&
                   "Phi predecessor not found");
        }
    }

    return getSolver().check() == z3::sat;
}

// ============================================================
// 7. Translate an entire execution path
// ============================================================

bool SSE::translatePath(std::vector<const ICFGEdge*>& edges)
{
    for (const ICFGEdge* edge : edges)
    {
        if (const IntraCFGEdge* intra =
                SVFUtil::dyn_cast<IntraCFGEdge>(edge))
        {
            if (!handleIntra(intra))
                return false;
        }
        else if (const CallCFGEdge* call =
                     SVFUtil::dyn_cast<CallCFGEdge>(edge))
        {
            handleCall(call);
        }
        else if (const RetCFGEdge* ret =
                     SVFUtil::dyn_cast<RetCFGEdge>(edge))
        {
            handleRet(ret);
        }
        else
        {
            assert(false && "Unexpected ICFG edge");
        }

        if (getSolver().check() != z3::sat)
            return false;
    }

    return true;
}

// ============================================================
// 8. Start analysis from the global entry node
// ============================================================

void SSE::analyse()
{
    for (const ICFGNode* source : identifySources())
    {
        assert(SVFUtil::isa<GlobalICFGNode>(source));

        for (const ICFGNode* sink : identifySinks())
        {
            visited.clear();
            callstack.clear();
            path.clear();

            resetSolver();
            z3Mgr->resetZ3ExprMap();

            const IntraCFGEdge startEdge(
                nullptr,
                const_cast<ICFGNode*>(source)
            );

            reachability(&startEdge, sink);
        }
    }
}
