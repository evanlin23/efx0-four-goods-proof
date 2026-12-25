#!/usr/bin/env python3
"""Run the algorithmic proof of "EFX0 for additive agents who value at most four goods" and check every round.

    python3 examples/check_examples.py          (from anywhere; about two minutes)

Exit status 0 iff every check passes. One process, standard library only, exact integer arithmetic only (no
floats in any computation; time.time() is used for the timing lines only). All random generators have fixed
seeds, so the output is reproducible (except the timings).

WHICH TEXT THIS PROGRAM FOLLOWS
"The text" in this file is the first written proof of the theorem, proof/ALGO_TARGET4.md in the first release of the
repository (commit 239fa1e4dcb5fa9520e2716f3253b0d84b1801ed). All numbers of sections and lemmas below refer to that
text. The proof in the present paper and in Lean uses the same states, scale, exchanges, arcs and commits, but it
organises the choice of the arcs differently, and it has no component Phi in the key. The key here was changed in the
same way. So the program tests the definitions, the theorem and a closely related algorithm. It does not run the
loadings of the present paper. Its section [PAPER2] checks the numbers that the present paper prints.

WHAT THE PROGRAM DOES
The proof is an algorithm that works in rounds on a pair (P, C): a regular state P and a commit system C. A round
ends in a valid split (an EFX0 allocation) or in an improvement, a pair (P', C') with a lexicographically larger
key (Sigma, |C|, -Lambda). Part E of this file implements a round as the text states it. Where the text says
"contradiction" or "improvement", the improving exchange is built and returned. Where the text uses a fact that
it proved from "there is no improvement" (Lemma 3.2, no cycle of successors, Lemma 3.3, 3.4(c), the own edge in
4.2, Lemma 5.1), the round first searches for the improving exchange and returns it if it exists.

WHAT IS CHECKED, AND HOW
Part D is a second, independent reading of the definitions. It sees only the values, the bases, the set C and the
result of a round, never the bookkeeping of part E (kinds of agents, zones, arcs, piles, legs). It computes
edges by brute force over subsets. For every round it checks
  * the state before and after: bases disjoint and admissible, (V1), (V2), (V3), regular;
  * C is a commit system: members lazy, T_u an edge of somebody else, a claim on e(u), T_u strictly contains
    B_e(u), costs pairwise disjoint;
  * an improvement has a strictly larger key; where the text claims that Sigma rises, this is checked;
  * the hypotheses (E1)-(E5) of Lemma 3.1 for every exchange that is carried out;
  * a valid split is a valid split (every good of J goes to a free agent, no bundle strictly contains an edge
    of another agent), it is EFX0 for the perturbed values, and the completed allocation is EFX0 for the
    ORIGINAL values, by the raw definition (goods of value zero included).
Part E also tests the intermediate claims of the text where this is cheap: 3.4(a), unique parents, the shape of
arcs (exit not in Q, not the main), the claims of Steps 1 and 2, disjoint regions, 5.2 (one landing per soft
agent), the bound on the cost in case 6, invariant (I), "a released last giver of a leg alone is in S",
that a leg ends at a node, that no agent moves twice in one exchange. A false claim is a failure.
The explicit perturbation v' = 16 v + 2^r is verified for every instance: agents stay critical, all subset
sums of R_i are distinct, and no strict inequality between two subset sums of an agent is reversed.

BROKEN VARIANTS
The same harness runs with one deliberately wrong rule at a time (see VARIANTS). For each variant the independent
checks of part D must report at least one failure. A variant that is not caught is a failure of the script.

SECTIONS OF THE OUTPUT
  [READ]    the choices made where the text leaves one
  [PAPER]   the instance with 6 agents and 12 goods in the appendix: a run of the algorithm of the text, not in the paper
  [PAPER2]  the example of the Introduction, the example with two agents at the end of Section 3, and the numbers that
            the paper prints about the instance with 6 agents
  [GEN]     general random instances (ties, zeros, agents that are not critical), end to end
  [STR]     critical agents with shared tops; greedy start states and random regular start states
  [PLANT]   planted states (CORPUS at the end of the file, and the generator plant() with mutate())
  [BRANCH]  how often each branch of the text occurred, and which branches never occurred
  [VAR]     the broken variants
  [EXH]     n = 3, m = 5, values in {0, 1, 2}: an EFX0 allocation exists, by a search that does not use the proof
  [FINDINGS] printed only if the algorithm as stated fails a check: the smallest failing instance

WHAT IS NOT CHECKED
Tests are not a proof. The arguments of the text are not checked, only their conclusions on the instances that
are run. Branches of Section 7 are rare on random instances; they are reached from planted states (part G), and
the branch table at the end says which branches were never reached. n is at most 20 here. The remark on
polynomial time is not tested. The scale phi is one fixed choice with random gaps.

HOW THE TEXT MAPS TO THE CODE (item numbers of the proof text)
  1.1 reduction, perturbation            reduce(), perturb_checked()
  Section 2: classes, admissible bases,  class Agent (part C, used by the algorithm), class Raw (part D, used by
    edges 2.2, scale, kinds, key           the checks); Round.build() computes the kinds S, Q, U, z_t, n_t
  "Regular states exist"                 greedy_state()
  "Chains" (Section 2), zone (3.4)       Round.chain(), Round.zone(), Round.kids; Raw.chain_end() for the checks
  claims, commits, commit systems        Raw.commit_errors()
  Lemma 2.1, valid split                 Raw.split_errors(), is_efx0()
  Lemma 3.1 (E1)-(E5), (S1), (S2)        Raw.exchange_errors()
  Lemma 3.2, successor cycles, 3.3,      Round.basic()
    3.4(a), 3.4(c)
  3.5 easy cases                         Round.easy()
  arcs, 4.1(a), (b) (giving)             class Arc, Round.give()
  4.2 (placement), 4.1(c) for x = m      Round.place(), Round.own_edge()
  Steps 0, 1, 2, Lemma 5.1, 5.2          Round.load_commits(), load_S(), cycle_51(), load_soft(), load()
  6.1 legs (follow, carry out)           Round.trace(), Round.carry()
  Lemma 6.3 (h1), (h2), Lemma 6.4        Round.leg_alone(), Round.start()
  Section 7, cases 1-6, release, (I)     Round.path()
  Lemma 7.2 (closing), Lemma 7.3         Round.close(), Round.case3()
  Section 8 (the rounds)                 run_core(), run_instance()
Section 11 of the text (possible simplifications) is not part of the algorithm and is not used.

READINGS CHOSEN WHERE THE TEXT LEAVES A CHOICE (also printed in section [READ])
  R1  "A fixed order of the agents" for chains: the agent of Q with the smallest index.
  R2  Case 6 with two goods in the cost: g1 is a random good of D ("either good may be called g1").
  R3  4.2: the shields go through N in increasing order of the agents; a shielding agent takes a random good of
      those it may take. If several arcs exist, one is chosen at random, also in Section 7.
  R4  n_t is a random member of U_t, chosen again in every round. m_1 is a random agent of U. S and the soft
      agents are loaded in random order.
  R5  (E4) "nor inside a base that stays the same" is read as "strictly inside".
  R6  In 7.3 "the last node on the path" is the last in the order: main of leg 1, agents landed on in leg 1, main
      of leg 2, ...
  R7  s(y) for a frozen y that is not z_t: the needing agent with the smallest index. For z_t with U_t empty: the
      member of low_t with the smallest index.
  R8  Lemma 3.3 is searched in the form of its proof: an edge inside J that is inclusion-minimal among all edges
      inside J and is a hard edge of some agent. Lemma 3.2 is searched for free agents and sets of at most two
      goods, as stated.
  R9  In 3.5 the agent that takes J is chosen at random among those the text allows.
"""
import itertools
import random
import sys
import time
import traceback
from collections import Counter

FAILS = []
LOG = []


def out(s=''):
    print(s, flush=True)
    LOG.append(s)


def check(cond, msg):
    out(('  ok    ' if cond else '  FAIL  ') + msg)
    if not cond:
        FAILS.append(msg)


# ============================================================================================ A. raw definitions
def val(vi, S):
    """v_i(S) for an additive valuation vi: dict good -> value (a missing good has value 0)."""
    return sum(vi.get(g, 0) for g in S)


def is_efx0(v, X):
    """EFX0 (Theorem 1), raw definition: v_i(X_i) >= v_i(X_j minus {h}) for all agents i != j and EVERY good h in
    X_j, also goods that i values at 0. v[i]: dict good -> value; X: list of sets."""
    n = len(X)
    for i in range(n):
        vi = v[i]
        own = val(vi, X[i])
        for j in range(n):
            if j != i:
                tot = val(vi, X[j])
                for h in X[j]:
                    if tot - vi.get(h, 0) > own:
                        return False
    return True


def is_complete(X, m):
    """X is a partition of the goods 0, ..., m-1 (every good in exactly one bundle)."""
    return sorted(g for B in X for g in B) == list(range(m))


def bits(x):
    """the goods of a set (a bit mask) as a list of one-bit masks"""
    r = []
    while x:
        low = x & -x
        r.append(low)
        x ^= low
    return r


def pc(x):
    return x.bit_count()


def goods_of(x):
    """a bit mask as a sorted list of good numbers"""
    return [b.bit_length() - 1 for b in bits(x)]


def submasks(F):
    """all subsets of the mask F, the empty set included"""
    r = []
    s = F
    while True:
        r.append(s)
        if not s:
            return r
        s = (s - 1) & F


# ============================================================================================ B. Section 1
def reduce(v, n, m):
    """Lemma 1.1 as a procedure. Repeatedly, with R_i restricted to the remaining goods: an agent with R_i empty
    gets nothing and is deleted; an agent with a good a worth at least all its other remaining goods together
    gets {a}, and both are deleted. If no agent is left, the remaining goods go to the agent deleted last.
    Returns (partial bundles, core agents, core goods, last deleted agent)."""
    agents = list(range(n))
    goods = set(range(m))
    partial = [set() for _ in range(n)]
    last = None
    progress = True
    while progress and agents:
        progress = False
        for i in agents:
            R = [g for g in sorted(goods) if v[i].get(g, 0) > 0]
            if not R:
                agents.remove(i)
                last = i
                progress = True
                break
            a = max(R, key=lambda g: (v[i][g], -g))
            if 2 * v[i][a] >= sum(v[i][g] for g in R):
                partial[i] = {a}
                goods.discard(a)
                agents.remove(i)
                last = i
                progress = True
                break
    if not agents and last is not None:
        partial[last] |= goods
        goods = set()
    return partial, list(agents), sorted(goods), last


def perturb_checked(vi, R):
    """Lemma 1.1, second part, in the explicit form v'(g) = 16 v(g) + 2^r for the r-th good g of R_i (R sorted by
    name). Returns (v', list of errors). The three properties are verified here, not assumed: the agent stays
    critical, all subsets of R_i have different values, and v(A) < v(B) implies v'(A) < v'(B) for all A, B."""
    w = {g: 16 * vi[g] + (1 << r) for r, g in enumerate(R)}
    errs = []
    tot = sum(w.values())
    if not all(2 * w[g] < tot for g in R):
        errs.append('not critical after the perturbation')
    subs = [c for k in range(len(R) + 1) for c in itertools.combinations(R, k)]
    old = [sum(vi[g] for g in c) for c in subs]
    new = [sum(w[g] for g in c) for c in subs]
    if len(set(new)) != len(new):
        errs.append('two subsets of R_i have the same value after the perturbation')
    for x in range(len(subs)):
        for y in range(len(subs)):
            if old[x] < old[y] and not new[x] < new[y]:
                errs.append('a strict inequality is not kept by the perturbation')
    return w, errs


# ============================================================================================ C. agents (algorithm)
class Agent:
    """A critical agent with distinct subset sums, as the algorithm of part E sees it. Sets are bit masks.
    a, b, c, d: the goods in decreasing value (d = 0 for three goods); K = {c, d} for a mild agent;
    sv: value of every subset of R; adm: dict admissible base -> phi (the scale of Section 2)."""

    def __init__(self, vi, rng=None):
        gs = sorted(vi, key=lambda g: (-vi[g], g))
        self.k = len(gs)
        self.gm = [1 << g for g in gs]
        self.R = sum(self.gm)
        self.sv = {}
        for s in submasks(self.R):
            self.sv[s] = sum(vi[g] for g in gs if s >> g & 1)
        self.total = self.sv[self.R]
        self.a, self.b, self.c = self.gm[:3]
        self.d = self.gm[3] if self.k == 4 else 0
        va, vb, vc = (vi[g] for g in gs[:3])
        vd = vi[gs[3]] if self.k == 4 else 0
        self.va, self.vb = va, vb
        four = self.k == 4
        self.mild = four and vb < vc + vd < va
        self.locked = four and va < vb + vd and va + vd < vb + vc
        self.K = (self.c | self.d) if self.mild else 0
        self.ad = (self.a | self.d) if self.locked else -1
        self._edges = {}
        # admissible bases and the scale
        pis = {}
        for s in self.sv:
            ok = pc(s) <= 1 or self.safe(s)
            if pc(s) == 2 and not s & self.a and self.sv[s] > va:
                ok = True
            if self.mild and s == self.K:
                ok = True
            if s == self.ad:
                ok = True
            if ok:
                pis[s] = vb + vd if s == self.ad else self.sv[s]
        f, last, rank = 0, None, {}
        for p in sorted(set(x for s, x in pis.items() if s != self.K or not self.mild)):
            f += rng.randint(1, 3) if rng else 1
            rank[p] = f
        self.adm = {}
        for s, p in pis.items():
            if self.mild and s == self.K:
                self.adm[s] = 0
            elif self.mild:
                self.adm[s] = rank[p] - rank[vb] if p <= vb else 1 if s == self.a else rank[p] - rank[va] + 1
            else:
                self.adm[s] = rank[p]

    def safe(self, s):
        return 2 * self.sv[s] > self.total

    def edges(self, B):
        """the edges at B: sets T in R minus B worth more than B, such that no T minus one good is worth more"""
        r = self._edges.get(B)
        if r is None:
            r = []
            vB = self.sv[B]
            for T in submasks(self.R & ~B):
                if self.sv[T] > vB and all(self.sv[T ^ g] <= vB for g in bits(T)):
                    r.append(T)
            self._edges[B] = r
        return r


class Core:
    """A reduced, perturbed instance: n critical agents, the set G of goods (bit mask), values w[i]: dict
    good -> integer > 0 on R_i. ags is the view of the algorithm, raw the view of the independent checks."""

    def __init__(self, w, G, rng=None):
        self.n = len(w)
        self.w = w
        self.G = G
        self.ags = [Agent(wi, rng) for wi in w]
        self.raw = Raw(w, G)
        self.scale_errors = self.raw.set_scale([ag.adm for ag in self.ags])

    def describe(self, B=None, C=None):
        s = [f'n = {self.n}, goods {goods_of(self.G)}']
        for i, wi in enumerate(self.w):
            t = ', '.join(f'g{g}:{x}' for g, x in sorted(wi.items(), key=lambda q: -q[1]))
            if B is not None:
                t += f'   base {goods_of(B[i])}'
            s.append(f'agent {i}: {t}')
        if C:
            s.append('C = ' + ', '.join(f'{u}: T = {goods_of(T)}' for u, T in sorted(C.items())))
        return s


# ============================================================================================ D. independent checks
class Raw:
    """The definitions of Sections 1 and 2 and of Lemma 3.1, read a second time. Nothing here uses part E."""

    def __init__(self, w, G):
        self.w = w
        self.n = len(w)
        self.G = G
        self.R = [sum(1 << g for g in wi) for wi in w]
        self.order = [[1 << g for g in sorted(wi, key=lambda g: -wi[g])] for wi in w]
        self._val = [dict() for _ in w]
        self._edges = [dict() for _ in w]
        self._adm = [dict() for _ in w]
        self.mild = []
        self.locked = []
        for i, o in enumerate(self.order):
            x = [self.val(i, g) for g in o]
            four = len(o) == 4
            self.mild.append(four and x[1] < x[2] + x[3] < x[0])
            self.locked.append(four and x[0] < x[1] + x[3] and x[0] + x[3] < x[1] + x[2])
        self.top = [o[0] for o in self.order]
        self.bb = [o[1] for o in self.order]
        self.K = [(o[2] | o[3]) if self.mild[i] else None for i, o in enumerate(self.order)]
        self.phi = None

    def val(self, i, X):
        X &= self.R[i]
        r = self._val[i].get(X)
        if r is None:
            r = sum(self.w[i][g] for g in goods_of(X))
            self._val[i][X] = r
        return r

    def edges(self, i, B):
        """inclusion-minimal sets T inside R_i minus B with v_i(T) > v_i(B)"""
        r = self._edges[i].get(B)
        if r is None:
            vB = self.val(i, B)
            better = [T for T in submasks(self.R[i] & ~B) if self.val(i, T) > vB]
            r = [T for T in better if not any(S != T and S & ~T == 0 for S in better)]
            self._edges[i][B] = r
        return r

    def safe(self, i, B):
        return self.val(i, B) > self.val(i, self.R[i] & ~B)

    def admissible(self, i, B):
        r = self._adm[i].get(B)
        if r is None:
            o = self.order[i]
            r = B & ~self.R[i] == 0 and (
                pc(B) <= 1 or self.safe(i, B)
                or (pc(B) == 2 and not B & o[0] and self.val(i, B) > self.val(i, o[0]))
                or (self.mild[i] and B == self.K[i])
                or (self.locked[i] and B == o[0] | o[3]))
            self._adm[i][B] = r
        return r

    def pi(self, i, B):
        o = self.order[i]
        if self.locked[i] and B == o[0] | o[3]:
            return self.val(i, o[1] | o[3])
        return self.val(i, B)

    def set_scale(self, tables):
        """take the scale phi of the algorithm and check the properties that Section 2 asks for"""
        self.phi = tables
        errs = []
        for i, tab in enumerate(tables):
            adm = [B for B in submasks(self.R[i]) if self.admissible(i, B)]
            if sorted(adm) != sorted(tab):
                errs.append(f'agent {i}: phi is not defined exactly on the admissible bases')
                continue
            if self.mild[i]:
                if tab[self.bb[i]] != 0 or tab[self.K[i]] != 0 or tab[self.top[i]] != 1:
                    errs.append(f'agent {i}: mild exception of the scale')
                adm = [B for B in adm if B != self.K[i]]
            for B in adm:
                for B2 in adm:
                    p, p2 = self.pi(i, B), self.pi(i, B2)
                    if (p < p2) != (tab[B] < tab[B2]) or (p == p2) != (tab[B] == tab[B2]):
                        errs.append(f'agent {i}: phi is not increasing in pi')
        return errs

    # ---- states
    def info(self, B):
        """J, the needed goods and the frozen agents of a state, from the definitions"""
        used = 0
        for X in B:
            used |= X
        J = self.G & ~used
        needed = 0
        for i in range(self.n):
            for T in self.edges(i, B[i]):
                if pc(T) == 1:
                    needed |= T
        frozen = [pc(B[i]) == 1 and bool(B[i] & needed) for i in range(self.n)]
        return J, needed, frozen

    def low(self, i, B):
        return self.mild[i] and self.val(i, B[i]) < self.val(i, self.top[i])

    def state_errors(self, B):
        """[] iff the state is admissible, valid ((V1), (V2), (V3)) and regular"""
        errs = []
        used = 0
        for i, X in enumerate(B):
            if X & ~self.G or X & used:
                errs.append(f'the base of agent {i} is not disjoint from the others')
            used |= X
            if not self.admissible(i, X):
                errs.append(f'the base of agent {i} is not admissible')
        if errs:
            return errs
        J, needed, frozen = self.info(B)
        if needed & J:
            errs.append('(V1): a good of J is needed')
        for i, X in enumerate(B):
            if pc(X) >= 2 and X & needed:
                errs.append(f'(V2): a good in the base of agent {i} is needed')
        for i in range(self.n):
            for T in self.edges(i, B[i]):
                for j in range(self.n):
                    if j != i and T & ~B[j] == 0 and T != B[j]:
                        errs.append(f'(V3): the base of agent {j} strictly contains an edge of agent {i}')
        for i in range(self.n):
            if self.low(i, B):
                t = self.top[i]
                if not any(self.mild[z] and self.top[z] == t and B[z] == t for z in range(self.n)):
                    errs.append(f'not regular: agent {i} is low and no mild agent with the same top holds it')
        return errs

    def key(self, B, C):
        Sigma = sum(self.phi[i][B[i]] for i in range(self.n))
        Lam = sum(1 for i in range(self.n) if self.mild[i] and B[i] == self.K[i])
        return (Sigma, len(C), -Lam)

    def in_Q(self, i, B):
        return pc(B[i]) >= 2 and not self.safe(i, B[i]) and not (self.mild[i] and B[i] == self.K[i])

    def chain_end(self, u, B):
        """e(u) for a lazy u (Section 2, "Chains")"""
        z = u
        seen = {u}
        while True:
            nxt = None
            for q in range(self.n):
                if q not in seen and self.in_Q(q, B) and B[z] in self.edges(q, B[q]):
                    nxt = q
                    break
            if nxt is None:
                return z
            seen.add(nxt)
            z = nxt

    def commit_errors(self, B, C):
        """[] iff C (dict u -> T_u) is a commit system of the state B, by the definitions of Section 2"""
        errs = []
        J, needed, frozen = self.info(B)
        costs = 0
        for u, T in sorted(C.items()):
            if not (self.mild[u] and B[u] == self.K[u]):
                errs.append(f'commit of {u}: the agent is not lazy')
                continue
            e = self.chain_end(u, B)
            if frozen[e]:
                errs.append(f'commit of {u}: e(u) is not free')
            if not (B[e] & ~T == 0 and T != B[e]):
                errs.append(f'commit of {u}: T does not strictly contain the base of e(u)')
            if T & ~(B[e] | J):
                errs.append(f'commit of {u}: T is not inside B_e + J')
            if not any(x != e and T in self.edges(x, B[x]) for x in range(self.n)):
                errs.append(f'commit of {u}: T is not an edge of an agent other than e(u)')
            for x in range(self.n):
                if x != e:
                    for T2 in self.edges(x, B[x]):
                        if T2 != T and T2 & ~T == 0:
                            errs.append(f'commit of {u}: an edge of agent {x} lies strictly inside T (no claim)')
            D = T & ~B[e]
            if D & costs:
                errs.append(f'commit of {u}: its cost meets another cost')
            costs |= D
        return errs

    def split_errors(self, B, X):
        """[] iff X is a valid split of the state B (Section 2), and EFX0 for the values of the core"""
        errs = []
        J, needed, frozen = self.info(B)
        used = 0
        for i in range(self.n):
            if X[i] & used:
                errs.append('split: two bundles meet')
            used |= X[i]
            if B[i] & ~X[i]:
                errs.append(f'split: agent {i} lost a good of its base')
            if X[i] != B[i] and frozen[i]:
                errs.append(f'split: the frozen agent {i} got a good of J')
        if used != self.G:
            errs.append('split: not all goods are given out')
        for i in range(self.n):
            for T in self.edges(i, B[i]):
                for j in range(self.n):
                    if j != i and T & ~X[j] == 0 and T != X[j]:
                        errs.append(f'split: the bundle of agent {j} strictly contains an edge of agent {i}')
        if not errs:
            for i in range(self.n):
                own = self.val(i, X[i])
                for j in range(self.n):
                    if j != i:
                        for h in bits(X[j]):
                            if self.val(i, X[j] ^ h) > own:
                                errs.append('Lemma 2.1 fails: a valid split is not EFX0 for the core values')
        return errs

    def exchange_errors(self, B, B2):
        """The hypotheses (E1)-(E5) of Lemma 3.1 for the exchange P -> P', by their wording. Returns
        (errors, strict) where strict says whether (S1) or (S2) holds."""
        errs = []
        n = self.n
        J, needed, frozen = self.info(B)
        J2 = self.info(B2)[0]
        movers = [y for y in range(n) if B[y] != B2[y]]
        owner = {}
        for i in range(n):
            for g in bits(B[i]):
                owner[g] = i
        lowt = {}
        for i in range(n):
            if self.low(i, B):
                lowt.setdefault(self.top[i], []).append(i)

        def is_z(y):                                   # y = z_t with low_t not empty
            return self.mild[y] and B[y] == self.top[y] and self.top[y] in lowt

        newhold = {B2[y]: y for y in range(n)}
        fallers, receivers = [], []
        for y in movers:
            t = B[y]
            fall = (is_z(y) and B2[y] in (self.bb[y], self.K[y]) and newhold.get(t) in lowt[t])
            if fall:
                fallers.append(y)
                receivers.append(newhold[t])
        # (E1)
        chk = J2
        for y in movers:
            if pc(B2[y]) >= 2:
                chk |= B2[y]
        for g in bits(chk):
            if not g & J and frozen[owner[g]]:
                errs.append('(E1): a good of J\' or of a new base with two or more goods comes from a frozen agent')
        # (E2)
        for y in movers:
            if y in fallers:
                continue
            if self.phi[y][B2[y]] < self.phi[y][B[y]]:
                errs.append(f'(E2): agent {y} loses phi and is no faller')
            if self.mild[y] and B[y] == self.K[y] and B2[y] == self.bb[y]:
                errs.append(f'(E2): agent {y} goes from {{c,d}} to {{b}}')
        # (E3)
        for y in movers:
            T = B2[y]
            if pc(T) > 3:
                errs.append(f'(E3): the new base of agent {y} has more than three goods')
            elif pc(T) == 3:
                if T not in self.edges(y, B[y]):
                    errs.append(f'(E3): the new base of agent {y} with three goods is not an edge of it')
                    continue
                inside = [x for x in range(n) for T2 in self.edges(x, B[x]) if T2 != T and T2 & ~T == 0]
                if T & ~J == 0 and not inside:
                    continue
                ok = False
                for o in movers:
                    if o != y and not frozen[o] and T & ~(B[o] | J) == 0 and all(x == o for x in inside):
                        ok = True
                if not ok:
                    errs.append(f'(E3): the new base of agent {y} is neither free in J nor a claim on a mover')
        # (E4)
        for f in fallers:
            if B2[f] == self.bb[f]:
                Kf = self.K[f]
                for y in range(n):
                    if y != f and Kf & ~B2[y] == 0 and Kf != B2[y]:
                        errs.append(f'(E4): K of the faller {f} lies strictly inside the base of agent {y}')
        # (E5)
        for y in movers:
            if is_z(y) and newhold.get(B[y]) not in lowt[B[y]]:
                errs.append(f'(E5): z_t = {y} moves and its top does not go to a member of low_t')
        # (S1), (S2)
        strict = False
        for y in movers:
            if is_z(y) and B2[y] in self.edges(y, B[y]):
                strict = True
            if y not in fallers and y not in receivers and self.phi[y][B2[y]] > self.phi[y][B[y]]:
                strict = True
        return errs, strict


# ============================================================================================ E. the algorithm
class Stuck(Exception):
    """The algorithm cannot go on as the text says (a step is undefined, or a stated fact is false)."""


class Arc:
    """An arc of m (Section 4): edge T, exit x, cost D. path is empty for a root arc and (q_1, ..., q_k) for a
    path arc with the good g. landing: T is the soft edge K_x of x."""
    __slots__ = ('m', 'x', 'T', 'D', 'path', 'g', 'landing')

    def __init__(self, m, x, T, D, path, g, landing):
        self.m, self.x, self.T, self.D, self.path, self.g, self.landing = m, x, T, D, path, g, landing


class Leg:
    __slots__ = ('main', 'arc', 'cheap', 'via', 'end', 'last')

    def __init__(self, main):
        self.main, self.arc, self.cheap, self.via, self.end, self.last = main, None, False, [], None, None


class Placement:
    __slots__ = ('bundles', 'shields', 'arcs', 'own')


# the deliberately wrong rules of the broken variants
VARIANTS = [
    ('noshield', 'Lemma 4.2 without the shielding: soft agents of N take no good'),
    ('easy_nosoft', '3.5, second case: the agent with the empty base keeps all of J, soft agents take nothing'),
    ('no_return', 'release: D_l is not given back to the pile and l keeps holding it together with the new good'),
    ('direct_full', 'case 5: a direct leg is carried out in full, and b in D is not tested'),
    ('skip_case3', 'case 3 of Section 7 is left out'),
    ('lazy_holds', 'case 6: the last giver is not released; e(v) holds the cost D and the leg is full'),
    ('skip_33', 'Lemma 3.3 is assumed without the search for its exchange'),
]


class Round:
    """One round on (P, C). run() returns ('split', X, why) or ('imp', B', add, why, strict): add is None, or a
    dict {u: T} of new commits to join to C if Sigma does not rise; strict says that the text claims a
    rise of Sigma."""

    def __init__(self, core, B, C, rng, var, st, claims):
        self.core, self.B, self.C, self.rng, self.var, self.st = core, list(B), dict(C), rng, var, st
        self.n = core.n
        self.ags = core.ags
        self.claim_fails = claims
        self.build()

    # ---- helpers
    def claim(self, cond, name):
        """an intermediate claim of the text; a false claim is recorded and the round goes on"""
        self.st['claim tested: ' + name] += 1
        if not cond:
            self.claim_fails.append(name)
        return cond

    def note(self, name):
        self.st[name] += 1

    def setb(self, new, i, X):
        if i in new and not self.var:
            raise Stuck(f'agent {i} moves twice in one exchange')
        new[i] = X

    def build(self):
        n, B, ags = self.n, self.B, self.ags
        used = 0
        for X in B:
            used |= X
        self.J = self.core.G & ~used
        self.E = [ags[i].edges(B[i]) for i in range(n)]
        need = 0
        for Ei in self.E:
            for T in Ei:
                if pc(T) == 1:
                    need |= T
        self.need = need
        self.frozen = [pc(B[i]) == 1 and bool(B[i] & need) for i in range(n)]
        self.live = [not ags[i].safe(B[i]) for i in range(n)]
        self.low = [ags[i].mild and ags[i].sv[B[i]] < ags[i].va for i in range(n)]
        self.lazy = [ags[i].mild and B[i] == ags[i].K for i in range(n)]
        self.soft = [ags[i].mild and B[i] == ags[i].b and not self.frozen[i] for i in range(n)]
        self.inS = [self.live[i] and not self.frozen[i] and pc(B[i]) == 1 and not self.soft[i] for i in range(n)]
        self.inQ = [self.live[i] and pc(B[i]) >= 2 and not self.lazy[i] for i in range(n)]
        self.Eq, self.tq = {}, {}
        for q in range(n):
            if self.inQ[q]:
                if len(self.E[q]) != 1 or pc(self.E[q][0]) != 2:
                    raise Stuck('Lemma 2.2(d) is false: an agent of Q does not have exactly one edge of two goods')
                self.Eq[q] = self.E[q][0]
                self.tq[q] = ags[q].a if self.E[q][0] & ags[q].a else ags[q].b
        # z_t and n_t
        self.lowt, self.zt, self.nt = {}, {}, {}
        for i in range(n):
            if self.low[i]:
                self.lowt.setdefault(ags[i].a, []).append(i)
        for t, mem in self.lowt.items():
            zs = [z for z in range(n) if ags[z].mild and ags[z].a == t and B[z] == t]
            if not zs:
                raise Stuck('the state is not regular')
            self.zt[t] = zs[0]
            us = [i for i in mem if self.soft[i] or self.lazy[i]]
            if us:
                self.nt[t] = self.rng.choice(us)
        self.kids = None

    def inU(self, i):
        return self.soft[i] or self.lazy[i]

    def is_node_z(self, x):
        """x = z_t for a top t with U_t not empty"""
        t = self.B[x]
        return self.zt.get(t) == x and t in self.nt

    def succ(self, y):
        """s(y) for a frozen agent y"""
        g = self.B[y]
        if self.zt.get(g) == y:
            return self.nt[g] if g in self.nt else self.lowt[g][0]
        for i in range(self.n):
            if i != y and g in self.E[i]:
                return i
        raise Stuck('a frozen agent without successor')

    def imp(self, new, why, strict=True, add=None):
        B2 = list(self.B)
        for i, X in new.items():
            B2[i] = X
        return ('imp', B2, add, why, strict)

    # ---- Lemma 3.2, successor cycles, Lemma 3.3, 3.4
    def basic(self):
        n, B, J, ags, rng = self.n, self.B, self.J, self.ags, self.rng
        # Lemma 3.2: a free agent x and an admissible T' inside B_x + J with at most two goods and larger phi
        cands = []
        for x in range(n):
            if not self.frozen[x]:
                lim = B[x] | J
                fx = ags[x].adm[B[x]]
                for T, f in ags[x].adm.items():
                    if f > fx and pc(T) <= 2 and T & ~lim == 0:
                        cands.append((x, T))
        if cands:
            x, T = rng.choice(cands)
            return self.imp({x: T}, 'Lemma 3.2 (own improvement)')
        # a cycle of successors of frozen agents
        for y in range(n):
            seen = []
            x = y
            while self.frozen[x] and x not in seen:
                seen.append(x)
                x = self.succ(x)
            if self.frozen[x]:
                cyc = seen[seen.index(x):]
                new = {}
                for z in cyc:
                    self.setb(new, self.succ(z), B[z])
                return self.imp(new, 'cycle of successors of frozen agents')
        # Lemma 3.3: an edge inside J, minimal among all edges inside J, that is a hard edge of somebody
        if 'skip_33' not in self.var:
            inJ = [(T, i) for i in range(n) for T in self.E[i] if T & ~J == 0]
            hard = []
            for T, i in inJ:
                if any(S != T and S & ~T == 0 for S, _ in inJ):
                    continue
                if not (self.soft[i] and T == ags[i].K):
                    hard.append((T, i))
            if hard:
                T, x = rng.choice(hard)
                new = {x: T}
                while self.frozen[x]:
                    y = self.succ(x)
                    self.setb(new, y, B[x])
                    x = y
                return self.imp(new, 'Lemma 3.3 (hard edge in J)')
        # 3.4(a), and children
        par = {}
        for q in self.Eq:
            E = self.Eq[q]
            self.claim(not self.tq[q] & J, '3.4(a): t_q is not in J')
            if ags[q].locked:
                self.claim(not E & J, '3.4(a): E_q does not meet J for a locked q')
            ps = [y for y in range(n) if y != q and (self.inS[y] or self.inU(y) or self.inQ[y])
                  and E & ~(B[y] | J) == 0]
            self.claim(len(ps) <= 1, '3.4: a pair holder has at most one parent')
            if ps:
                par[q] = ps[0]
                self.claim(bool(self.tq[q] & B[ps[0]]), '3.4: t_q lies in the base of the parent')
        self.par = par
        self.kids = [[] for _ in range(n)]
        for q, y in par.items():
            self.kids[y].append(q)
        # 3.4(c): a cycle of children in Q
        for q0 in par:
            x, seen = q0, []
            while x in par and self.inQ[par[x]] and x not in seen:
                seen.append(x)
                x = par[x]
            if x in seen:
                cyc = seen[seen.index(x):]                      # cyc[k+1] is the parent of cyc[k]
                new = {}
                if all(ags[q].locked for q in cyc):
                    for q in cyc:
                        new[q] = self.Eq[q]
                    return self.imp(new, '3.4(c) cycle of children, all locked')
                for k, q in enumerate(cyc):
                    child = cyc[k - 1]
                    new[q] = self.tq[q] | (B[q] & ~self.tq[child])
                return self.imp(new, '3.4(c) cycle of children, not all locked')
        return None

    def chain(self, u):
        """the chain of u (Section 2, "Chains"); for an agent with one good it is u alone"""
        r = [u]
        if self.lazy[u]:
            while True:
                nxt = None
                for q in sorted(self.Eq):
                    if q not in r and self.Eq[q] == self.B[r[-1]]:
                        nxt = q
                        break
                if nxt is None:
                    break
                r.append(nxt)
        return r

    def zone(self, m):
        z, todo = 0, self.chain(m)
        while todo:
            y = todo.pop()
            z |= self.B[y]
            todo.extend(self.kids[y])
        return z

    # ---- 3.5
    def easy(self):
        n, B, J, ags = self.n, self.B, self.J, self.ags
        if not any(self.live):
            X = list(B)
            X[self.rng.randrange(n)] |= J
            return ('split', X, '3.5: nobody is live')
        empt = [o for o in range(n) if self.live[o] and not self.frozen[o] and B[o] == 0]
        if empt:
            o = self.rng.choice(empt)
            X = list(B)
            X[o] |= J
            if 'easy_nosoft' not in self.var:
                for j in range(n):
                    if self.soft[j]:
                        K = ags[j].K
                        if K & ~X[o] == 0 and K != X[o]:
                            g = self.rng.choice(bits(K))
                            X[o] ^= g
                            X[j] |= g
                            self.note('3.5: a soft agent takes a good from the agent with the empty base')
            return ('split', X, '3.5: a live free agent with an empty base')
        if not any(self.inS) and not any(self.inU(i) for i in range(n)):
            self.claim(not any(self.frozen), '3.5: no frozen agents if S and U are empty')
            leaves = [q for q in self.Eq if not any(self.inQ[c] for c in self.kids[q])]
            if not leaves:
                raise Stuck('3.5, third case: no agent of Q without a child')
            X = list(B)
            X[self.rng.choice(leaves)] |= J
            return ('split', X, '3.5: S and U are empty')
        return None

    # ---- Lemma 4.1
    def give(self, new, arc, W):
        """The chain (without m) and the path of the arc get their new bases, so that the goods W leave the
        zone of m. W is T minus D in full, and one good {h} if the arc is carried out cheaply."""
        ch = self.chain(arc.m)
        for z in ch[1:]:
            self.setb(new, z, self.Eq[z])
        e = ch[-1]
        if not arc.path:
            if W & ~self.B[e] and not self.var:
                raise Stuck('4.1: a root arc must give goods outside B_e')
            return
        for k in range(len(arc.path) - 1, -1, -1):
            q = arc.path[k]
            parent = arc.path[k - 1] if k else e
            if (not W or W & ~self.B[q]) and not self.var:
                raise Stuck('4.1: a path agent must give goods outside its base')
            keep = self.B[q] & ~W
            if keep:
                nb = self.tq[q] | keep
                self.claim(pc(nb) == 2, '4.1: new bases on the path are pairs')
                self.setb(new, q, nb)
                W = self.tq[q]
            else:
                self.setb(new, q, self.Eq[q])
                W = self.Eq[q] & ~arc.g
            if W & ~self.B[parent] and not self.var:
                raise Stuck('4.1: the agent before a path agent does not hold what it must give')

    # ---- Lemma 4.2
    def place(self, m, pile, N):
        B, rng, ags = self.B, self.rng, self.ags
        ch = self.chain(m)
        e = ch[-1]
        kd = self.kids[e]
        bund = []
        rest = pile
        firsts = []
        for g in bits(pile):
            o = [q for q in kd if self.Eq[q] & g]
            if not o:
                continue
            rest ^= g
            p = [rng.choice(o)]
            firsts.append(p[0])
            while True:
                o2 = [q for q in self.kids[p[-1]] if self.Eq[q] & ~(B[p[-1]] | g) == 0]
                if not o2:
                    break
                p.append(rng.choice(o2))
                if len(p) > self.n:
                    raise Stuck('4.2: a g-path does not end')
            bund.append([p[-1], g, tuple(p), g])
        self.claim(len(set(firsts)) == len(firsts), '4.2: the first agents of the g-paths are different')
        bund.insert(0, [e, rest, (), 0])
        pl = Placement()
        pl.shields = []
        if 'noshield' not in self.var:
            for j in N:
                Kj = ags[j].K
                for b in bund:
                    X = B[b[0]] | b[1]
                    if Kj & ~X == 0 and Kj != X:
                        t = Kj & b[1]
                        if not t:
                            if not b[2]:
                                break                          # K_j = B_e, the exception of (b)
                            t = b[1]
                            self.note('4.2 shield: the good g of a bundle B_y + g with K_j = B_y')
                        else:
                            self.note('4.2 shield: a good of K_j')
                        g = rng.choice(bits(t))
                        b[1] ^= g
                        pl.shields.append((j, g))
                        break
        pl.bundles = [(b[0], b[1]) for b in bund]
        pl.arcs = []
        pl.own = None
        for y, ex, path, g in bund:
            X = B[y] | ex
            ed = [(T, x) for x in range(self.n) if x != y for T in self.E[x] if T & ~X == 0 and T != X]
            for T, x in ed:
                if path:
                    self.claim(pc(T) == 2, '4.2: an edge strictly inside B_y + g has two goods')
                    if not self.claim(not self.inQ[x], '4.2: no agent of Q has an edge strictly inside B_y + g'):
                        continue
                    a = Arc(m, x, T, g, path, g, self.soft[x] and T == ags[x].K)
                    if x == m:
                        pl.own = a
                        continue
                else:
                    if any(S != T and S & ~T == 0 for S, _ in ed):
                        continue
                    if not self.claim(x != m, '4.2: the owner of a claim on e is not m'):
                        continue
                    if not self.claim(not self.inQ[x], '4.2: the owner of a claim on e is not in Q'):
                        continue
                    a = Arc(m, x, T, T & pile, (), 0, self.soft[x] and T == ags[x].K)
                if a.landing and x in N:
                    self.claim(a.T == B[e] and not a.D, '4.2(b): a landing on a member of N is the exception')
                    continue
                self.claim(pc(a.T) >= 2, 'arcs: T has at least two goods')
                pl.arcs.append(a)
        return pl

    def split(self, pl, why):
        X = list(self.B)
        for y, ex in pl.bundles:
            X[y] |= ex
        for j, g in pl.shields:
            X[j] |= g
        for y, ex in self.held.items():
            X[y] |= ex
        return ('split', X, why)

    def own_edge(self, a, who):
        """4.2 with 4.1(c): the main itself has an edge strictly inside a bundle B_y + g, and it gets this edge"""
        new = {}
        self.give(new, a, a.T & ~a.D)
        self.setb(new, a.m, a.T)
        return self.imp(new, '4.2: own edge of the main in its zone (' + who + ')')

    # ---- Section 5
    def load(self, m, a, holder):
        self.arc[m] = a
        self.Y &= ~a.D
        self.held[holder] = self.held.get(holder, 0) | a.D
        reg = self.zone(m) | a.D
        self.claim(not reg & self.regions, 'Section 5: regions of loaded agents are disjoint')
        self.regions |= reg
        self.claim(a.T & ~reg == 0, 'Section 5: T_m lies in region(m)')
        if a.landing:
            self.landings[a.x] = self.landings.get(a.x, 0) + 1
            self.claim(self.landings[a.x] == 1, '5.2: every soft agent is the exit of at most one landing')

    def load_commits(self):
        for u in sorted(self.C):
            T = self.C[u]
            e = self.chain(u)[-1]
            xs = [x for x in range(self.n) if x != e and T in self.E[x]]
            if not xs:
                raise Stuck('Step 0: a commit has no owner')
            x = self.rng.choice(xs)
            self.claim(x != u and not self.inQ[x], 'Step 0: a commit is an arc (exit not u, not in Q)')
            a = Arc(u, x, T, T & ~self.B[e], (), 0, False)
            self.claim(bool(a.D) and a.D & ~self.Y == 0, 'Step 0: the costs of C are disjoint and in J')
            self.load(u, a, e)
            self.note('Step 0: a commit is loaded')

    def load_S(self):
        Sv = [i for i in range(self.n) if self.inS[i]]
        self.rng.shuffle(Sv)
        softs = [j for j in range(self.n) if self.soft[j]]
        for o in Sv:
            pl = self.place(o, self.Y, softs)
            if pl.own:
                return self.own_edge(pl.own, 'Step 1')
            if not pl.arcs:
                self.note('4.2(a) in Step 1')
                return self.split(pl, 'valid split in Step 1')
            self.note('4.2(b) in Step 1')
            a = self.rng.choice(pl.arcs)
            self.claim(not a.landing, 'Step 1: the arc is hard')
            self.claim(bool(a.D) and a.D & ~self.Y == 0, 'Step 1: the cost is not empty')
            self.claim(bool(a.path) or bool(a.T & self.B[o]), 'Step 1: T meets zone(o)')
            self.note('Step 1: path arc' if a.path else 'Step 1: root arc')
            self.load(o, a, o)
            x = a.x
            self.claim(self.frozen[x] or self.inS[x], 'after Step 1: an exit of a hard arc is frozen or in S')
        return None

    def cycle_51(self):
        """Lemma 5.1: a cycle of s through agents of S and frozen agents is carried out"""
        for o in range(self.n):
            if not self.inS[o]:
                continue
            x, seen = o, []
            while x not in seen:
                if self.is_node_z(x):
                    break
                if not (self.inS[x] or self.frozen[x]):
                    raise Stuck('5.1: the walk along s leaves S and the frozen agents')
                seen.append(x)
                x = self.arc[x].x if self.inS[x] else self.succ(x)
            else:
                cyc = seen[seen.index(x):]
                new = {}
                for z in cyc:
                    if self.inS[z]:
                        a = self.arc[z]
                        self.give(new, a, a.T & ~a.D)
                        self.setb(new, a.x, a.T)
                    else:
                        self.setb(new, self.succ(z), self.B[z])
                return self.imp(new, 'Lemma 5.1 (cycle of s through S)')
        return None

    def load_soft(self):
        So = [j for j in range(self.n) if self.soft[j]]
        self.rng.shuffle(So)
        for v in So:
            N = [j for j in So if j != v and j not in self.arc]
            pl = self.place(v, self.Y, N)
            if pl.own:
                return self.own_edge(pl.own, 'Step 2')
            if not pl.arcs:
                self.note('4.2(a) in Step 2')
                return self.split(pl, 'valid split in Step 2')
            self.note('4.2(b) in Step 2')
            a = self.rng.choice(pl.arcs)
            self.claim(bool(a.D), 'Step 2: the cost is not empty')
            if a.landing and a.T & ~self.Y == 0:
                self.claim(a.x in self.arc, 'Step 2: a landing with K_j in Y goes to a loaded agent')
                self.note('Step 2, first case: landing on j with K_j in Y (6.3)')
                return self.leg_alone(a.x, 'h1', None, None)
            if not a.landing and not a.path and not a.T & self.B[v]:
                K = self.ags[v].K
                self.claim(K & ~a.T == 0 and pc(a.T) == 3, 'Step 2: a hard root arc inside Y is K_v + g')
                self.note('Step 2, second case: hard root arc inside Y (v becomes lazy and committed)')
                return self.imp({v: K}, 'Step 2: new commit of a soft agent', strict=False, add={v: a.T})
            self.claim(bool(a.path) or bool(a.T & self.B[v]), 'Step 2: T_v meets zone(v)')
            self.note('Step 2, third case: loaded with a ' + ('landing' if a.landing else 'hard arc')
                      + (', path arc' if a.path else ', root arc'))
            self.load(v, a, v)
        return None

    # ---- Section 6
    def trace(self, a):
        """follow a leg from the arc a without changing anything: (agents landed on, end n_t, last giver, z_t)"""
        via = []
        for _ in range(4 * self.n + 4):
            last = a.m
            if a.landing:
                if a.x not in self.arc:
                    raise Stuck('6.1: a landing on an agent that is not loaded')
                via.append(a.x)
                a = self.arc[a.x]
                continue
            x = a.x
            if self.is_node_z(x):
                return via, self.nt[self.B[x]], last, x
            while not self.inS[x]:
                if not self.frozen[x] or self.is_node_z(x):
                    raise Stuck('6.1: an exit of a hard arc is not frozen and not in S')
                x = self.succ(x)
            a = self.arc[x]
        raise Stuck('6.1: a leg does not end')

    def carry(self, new, a, cheap, stop=None):
        """carry out a leg from the arc a (6.1). cheap: z_t gets only b. stop: a landing on this agent ends it."""
        for _ in range(4 * self.n + 4):
            if a.landing:
                self.give(new, a, a.T & ~a.D)
                self.setb(new, a.x, a.T)
                if a.x == stop:
                    return
                a = self.arc[a.x]
                continue
            x = a.x
            if self.is_node_z(x):
                if cheap:
                    b = self.ags[x].b
                    self.claim(bool(b & a.T) and not b & a.D, '6.1: a cheap leg has b of z_t in T minus D')
                    self.give(new, a, b)
                    self.setb(new, x, b)
                    self.note('carried out: cheap leg')
                else:
                    self.give(new, a, a.T & ~a.D)
                    self.setb(new, x, a.T)
                    self.note('carried out: full leg')
                self.setb(new, self.nt[self.B[x]], self.B[x])
                return
            self.give(new, a, a.T & ~a.D)
            self.setb(new, x, a.T)
            while not self.inS[x]:
                y = self.succ(x)
                self.setb(new, y, self.B[x])
                x = y
            a = self.arc[x]
        raise Stuck('6.1: a leg does not end')

    def leg_alone(self, u, kind, z, beta):
        """Lemma 6.3. kind 'h1': u takes K_u. kind 'h2...': z takes {beta} and u takes the top."""
        via, end, last, _ = self.trace(self.arc[u])
        dr = last in self.released
        if dr:
            self.claim(self.inS[last], '6.3: a released last giver of a leg alone is in S')
            self.note('6.3 with a cheap leg (last giver released)')
        new = {}
        if end == u or end in via:
            self.carry(new, self.arc[end], dr)
            self.note(f'6.3 ({kind}): only the cycle, ' + ('the leg returns to u' if end == u
                                                         else 'the leg ends at an agent it lands on'))
        else:
            if kind == 'h1':
                self.setb(new, u, self.ags[u].K)
            else:
                self.setb(new, z, beta)
                self.setb(new, u, self.B[z])
            self.carry(new, self.arc[u], dr)
            self.note(f'6.3 ({kind}): head and whole leg')
        return self.imp(new, f'Lemma 6.3 ({kind[:2]})')

    def start(self, z, beta, where, giver=None):
        """b of z = z_t lies in a cost: Lemma 6.4 if n_t is lazy and not loaded, else Lemma 6.3 (h2)"""
        p = self.nt[self.B[z]]
        self.claim(p not in self.vis, '(h2): u is not on the path')
        if p not in self.arc:
            self.claim(self.lazy[p], '6.4: a node that is not loaded is lazy')
            if giver is not None:
                self.claim(giver not in self.C, '6.4: if b lies in D_l, then l is not in C')
            self.note('6.4, ' + where)
            return self.imp({z: beta, p: self.B[z]}, 'Lemma 6.4', strict=False)
        return self.leg_alone(p, 'h2, ' + where, z, beta)

    # ---- Section 7
    def close(self, p, L, leg, how):
        """Lemma 7.2: the path closes at p; leg is the closing leg"""
        L2 = L + [leg]
        i = self.vis[p]
        new = {}
        for k in range(i, len(L2)):
            lg = L2[k]
            st = self.arc[p] if (k == i and lg.main != p) else lg.arc
            self.carry(new, st, lg.cheap, p if k == len(L2) - 1 else None)
        self.note('7.2 closing: ' + how)
        self.note(f'7.2: cycle of {len(L2) - i} leg(s)' if len(L2) - i < 4 else '7.2: cycle of 4 or more legs')
        if leg.cheap:
            self.note('7.2: the closing leg is cheap')
        if any(lg.cheap for lg in L2[i:-1]):
            self.note('7.2: the cycle has a cheap leg before the closing leg')
        return self.imp(new, 'Lemma 7.2 (closing)')

    def case3(self, p, a, L, v):
        """Lemma 7.3"""
        f = self.zt[self.ags[p].a]
        Kf = self.ags[f].K
        i = self.vis[p]
        new = {}
        for k in range(i, len(L)):
            lg = L[k]
            st = self.arc[p] if (k == i and lg.main != p) else lg.arc
            self.carry(new, st, lg.cheap)
        e = self.chain(v)[-1]
        self.give(new, Arc(v, f, a.T, a.D, (), 0, False), Kf & self.B[e])
        self.setb(new, f, Kf)
        self.setb(new, p, self.B[f])
        self.note('7.3 with p = v' if p == v else '7.3 with p before v on the path')
        return self.imp(new, 'Lemma 7.3 (case 3)', strict=False, add={f: a.T})

    def path(self):
        n, B, ags, rng = self.n, self.B, self.ags, self.rng
        L, order = [], []
        vis = self.vis
        v = rng.choice([i for i in range(n) if self.inU(i)])
        for _ in range(n + 2):
            vis[v] = len(L)
            order.append(v)
            leg = Leg(v)
            store = None
            lazy_main = v not in self.arc
            if not lazy_main:
                a = self.arc[v]
                self.note('path: a loaded main')
            else:
                self.claim(self.lazy[v], 'Section 7: a main that is not loaded is lazy')
                self.note('path: a lazy main that is not loaded')
                pl = self.place(v, self.Y, ())
                self.claim(pl.own is None, '4.2: a lazy main has no edge in its own zone')
                if not pl.arcs:
                    self.note('4.2(a) in Section 7')
                    return self.split(pl, 'valid split in Section 7')
                self.note('4.2(b) in Section 7')
                a = rng.choice(pl.arcs)
                e = self.chain(v)[-1]
                Be = B[e]
                again = False
                while True:
                    hardroot = not a.landing and not a.path
                    if a.landing and a.T & ~self.Y == 0:
                        self.note('case 1')
                        self.claim(a.x in self.arc, 'case 1: all soft agents are loaded')
                        return self.leg_alone(a.x, 'h1', None, None)
                    if hardroot and Be & ~a.T == 0 and a.T != Be:
                        self.note('case 2')
                        return ('imp', list(B), {v: a.T}, 'case 2: new commit of a lazy main', False)
                    if hardroot and pc(a.T) == 3 and 'skip_case3' not in self.var:
                        cands = []
                        for u in order:
                            t = ags[u].a
                            if self.nt.get(t) == u and self.zt[t] != a.x:
                                Kz = ags[self.zt[t]].K
                                if Kz & ~a.T == 0:
                                    cands.append(u)
                        if cands:
                            self.note('case 3')
                            return self.case3(cands[-1], a, L, v)
                    if not a.landing and self.is_node_z(a.x):
                        z = a.x
                        p = self.nt[B[z]]
                        if p in vis:
                            self.note('case 4')
                            leg.arc = a
                            return self.close(p, L, leg, 'case 4, direct full leg to a node on the path')
                        self.note('case 5')
                        bz = ags[z].b
                        if 'direct_full' in self.var:
                            leg.arc, leg.cheap, leg.end, leg.last = a, False, p, v
                            break
                        if bz & a.D:
                            self.claim(bool(ags[z].K & (self.Y | self.zone(v))), '(h2): a good of K_z is in Y or in '
                                       'the zone of an agent that is not loaded')
                            return self.start(z, bz, 'b in the pile (case 5)')
                        self.note('case 5: direct leg (cheap)')
                        leg.arc, leg.cheap, leg.end, leg.last = a, True, p, v
                        break
                    self.note('case 6')
                    self.claim(pc(a.D) <= 2, 'case 6: the cost has at most two goods')
                    if pc(a.D) == 2:
                        self.claim(pc(a.T) == 3 and pc(a.T & Be) == 1, 'case 6: two goods in the cost only if T has '
                                   'three goods and meets B_e in one good')
                    if pc(a.D) == 2 and not again:
                        g1 = rng.choice(bits(a.D))
                        pl2 = self.place(v, g1, ())
                        if pl2.arcs:
                            self.note('case 6: two goods in the cost, 4.2(b) for g1, the arc is replaced')
                            a = rng.choice(pl2.arcs)
                            self.claim(pc(a.D) <= 1, 'case 6: the cost of the new arc has at most one good')
                            again = True
                            continue
                        self.note('case 6: two goods in the cost, 4.2(a), g1 is held in the zone of v')
                        store = pl2
                    break
            if leg.end is None:
                # follow the leg (case 6, or a loaded main)
                leg.arc = a
                b = a
                while b.landing:
                    j = b.x
                    if j in vis:
                        for q in leg.via:
                            vis[q] = len(L)
                        return self.close(j, L, leg, 'the leg lands on an agent on the path')
                    if j not in self.arc:
                        raise Stuck('Section 7: a landing on an agent that is not loaded')
                    leg.via.append(j)
                    b = self.arc[j]
                if lazy_main and a.landing:
                    self.landings[a.x] = self.landings.get(a.x, 0) + 1
                    self.claim(self.landings[a.x] == 1, '5.2: every soft agent is the exit of at most one landing')
                _, end, last, z = self.trace(a)
                leg.end, leg.last = end, last
                if end in vis or end in leg.via:
                    how = ('the leg lands on its own end' if end in leg.via else 'the end of the leg is on the path')
                    for q in leg.via:
                        vis.setdefault(q, len(L))
                    leg.cheap = last in self.released
                    return self.close(end, L, leg, how + (' (loaded main)' if not lazy_main else ' (case 6)'))
                for q in leg.via:
                    vis[q] = len(L)
                    order.append(q)
                self.claim(last not in self.released, '(I): if the path does not close, the last giver is not released')
                if not lazy_main:
                    leg.cheap = last in self.released
                    self.note('path: full leg of a loaded main')
                else:
                    self.claim(last in self.arc and last != v, 'case 6: the last giver is loaded')
                    if not a.D:
                        self.note('case 6: empty cost, full leg')
                    elif 'lazy_holds' in self.var:
                        self.Y &= ~a.D
                        self.held[e] = self.held.get(e, 0) | a.D
                    else:
                        al = self.arc[last]
                        bz = ags[z].b
                        if bz & al.D:
                            return self.start(z, bz, 'b held by the last giver (case 6)', last)
                        # release the last giver
                        self.claim(a.D & ~self.Y == 0, 'case 6: the cost lies in the pile')
                        self.Y &= ~a.D
                        rest = a.D
                        if store:
                            for y, ex in store.bundles:
                                if ex:
                                    self.held[y] = self.held.get(y, 0) | ex
                                    rest &= ~ex
                        self.claim(pc(rest) == 1, 'release: one good of D remains for the last giver')
                        self.claim(pc(B[last]) == 1, 'release: the last giver has one good in its base')
                        if 'no_return' in self.var:
                            self.held[last] |= rest
                        else:
                            self.held[last] = rest
                            self.Y |= al.D
                        self.released.add(last)
                        self.claim((self.inS[last] or last in leg.via) and not bz & al.D,
                                   '(I) at the release: l is in S or was landed on in this leg, and b is not in D_l')
                        self.note('release of an agent of S' if self.inS[last] else 'release of a soft agent')
                        leg.cheap = True
            L.append(leg)
            self.note(f'path: {len(L)} leg(s) and going on' if len(L) < 4 else 'path: 4 or more legs and going on')
            v = leg.end
            self.claim(v not in vis, 'Section 7: each main is new on the path')
        raise Stuck('Section 7: the path does not end')

    # ---- one round
    def run(self):
        r = self.basic()
        if r:
            return r
        r = self.easy()
        if r:
            return r
        self.Y = self.J
        self.arc, self.held, self.regions, self.landings = {}, {}, 0, {}
        self.released, self.vis = set(), {}
        self.load_commits()
        r = self.load_S()
        if r:
            return r
        r = self.cycle_51()
        if r:
            return r
        if not any(self.inU(i) for i in range(self.n)):
            raise Stuck('Lemma 5.1: U is empty although S is not')
        r = self.load_soft()
        if r:
            return r
        return self.path()


# ============================================================================================ F. the rounds
INDEP = ('state', 'commit', 'key', 'split', 'efx', 'hyp31')      # kinds of errors found by part D


def run_core(core, B, rng, var, st, max_rounds=3000, first=None, trace=None):
    """Section 8 on a core instance from the regular state B with C empty. Every round is checked by core.raw.
    Returns (X, errs, rounds): X the final bundles (masks) or None; errs a list of (kind, text)."""
    raw = core.raw
    errs = []
    C = {}
    e0 = raw.state_errors(B)
    if e0:
        return None, [('start', e0[0])], 0
    rounds = 0
    while True:
        rounds += 1
        if rounds > max_rounds:
            errs.append(('stuck', 'too many rounds'))
            return None, errs, rounds
        claims = []
        try:
            if first is not None and rounds == 1:
                st1 = Counter()
                try:
                    res = Round(core, B, C, rng, var, st1, claims).run()
                finally:
                    st.update(st1)
                    first.update(k for k in st1 if not k.startswith('claim'))
            else:
                res = Round(core, B, C, rng, var, st, claims).run()
        except Stuck as s:
            errs.append(('stuck', str(s)))
            errs.extend(('claim', c) for c in claims)
            return None, errs, rounds
        errs.extend(('claim', c + ' [in a round that ended with: ' + res[-2 if res[0] == 'imp' else -1] + ']')
                    for c in claims)
        if trace is not None:
            trace.append((raw.key(B, C), res[-2 if res[0] == 'imp' else -1], [goods_of(b) for b in B]))
        if res[0] == 'split':
            _, X, why = res
            st['round ends: ' + why] += 1
            se = raw.split_errors(B, X)
            errs.extend(('split', why + ': ' + x) for x in se)
            return X, errs, rounds
        _, B2, add, why, strict = res
        st['round ends: ' + why] += 1
        se = raw.state_errors(B2)
        if se:
            errs.extend(('state', 'after ' + why + ': ' + x) for x in se)
            return None, errs, rounds
        k1 = raw.key(B, C)
        up = raw.key(B2, {})[0] > k1[0]
        if up:
            C2 = {}
        else:
            C2 = dict(C)
            if add:
                C2.update(add)
            if strict:
                errs.append(('key', 'after ' + why + ': the text claims that Sigma rises, and it does not'))
            else:
                st['plateau: ' + why] += 1
        ce = raw.commit_errors(B2, C2)
        errs.extend(('commit', 'after ' + why + ': ' + x) for x in ce)
        k2 = raw.key(B2, C2)
        if not k2 > k1:
            errs.append(('key', f'after {why}: the key does not rise ({k1} -> {k2})'))
            return None, errs, rounds
        if B2 != B:
            he, s12 = raw.exchange_errors(B, B2)
            errs.extend(('hyp31', 'after ' + why + ': ' + x) for x in he)
            st['Lemma 3.1 checked'] += 1
            if not he and s12 and not up:
                errs.append(('key', 'Lemma 3.1: (S1) or (S2) holds and Sigma does not rise'))
        if ce:
            return None, errs, rounds
        B, C = B2, C2


def greedy_state(core, rng):
    """"Regular states exist": one mild agent for each top of mild agents takes its top; the others choose one
    after another their best remaining good, or nothing. The choices are random."""
    n = core.n
    order = list(range(n))
    rng.shuffle(order)
    B = [0] * n
    used = 0
    done = set()
    for i in order:
        ag = core.ags[i]
        if ag.mild and not used & ag.a:
            B[i] = ag.a
            used |= ag.a
            done.add(i)
    for i in order:
        if i not in done:
            for g in core.ags[i].gm:
                if not used & g:
                    B[i] = g
                    used |= g
                    break
    return B


def random_regular_state(core, rng, steps):
    """a regular state that is not the greedy one: random changes of single bases that keep the state regular"""
    B = greedy_state(core, rng)
    raw = core.raw
    for _ in range(steps):
        i = rng.randrange(core.n)
        others = 0
        for j, X in enumerate(B):
            if j != i:
                others |= X
        cand = [X for X in core.ags[i].adm if not X & others and X != B[i]]
        if not cand:
            continue
        B2 = list(B)
        B2[i] = rng.choice(cand)
        if not raw.state_errors(B2):
            B = B2
    return B


class Tally:
    """the results of one batch of instances"""

    def __init__(self):
        self.inst = self.cores = self.rounds = self.maxrounds = self.splits = self.skipped = 0
        self.errs = Counter()
        self.kinds = Counter()
        self.worst = None                          # the smallest failing instance: (size, lines)

    def add(self, errs, size, lines):
        for k, t in errs:
            self.errs[k + ': ' + t] += 1
            self.kinds[k] += 1
        if errs and (self.worst is None or size < self.worst[0]):
            self.worst = (size, [f'{k}: {t}' for k, t in errs[:6]] + lines())

    def independent(self):
        return sum(c for k, c in self.kinds.items() if k in INDEP)

    def total(self):
        return sum(self.kinds.values())


def run_instance(v, n, m, seed, var, st, tally, start=None, planted=None, first=None):
    """End to end: reduce (1.1), perturb, start state, rounds, completion; EFX0 by the raw definition for the
    ORIGINAL values v. start = k > 0: a random regular state after k random changes. planted: bases (lists of
    goods) for a critical instance."""
    rng = random.Random(seed)
    tally.inst += 1
    partial, cag, cgoods, last = reduce(v, n, m)
    X = [set(b) for b in partial]
    errs = []
    core = None
    B0 = None
    have = not cag
    if cag:
        w = []
        for i in cag:
            R = [g for g in cgoods if v[i].get(g, 0) > 0]
            wi, pe = perturb_checked(v[i], R)
            errs.extend(('perturb', x) for x in pe)
            if len(R) not in (3, 4):
                errs.append(('perturb', 'a critical agent does not have three or four goods'))
            w.append(wi)
        if errs:
            tally.add(errs, n * 100 + m, lambda: [f'original values: {v}'])
            return
        G = sum(1 << g for g in cgoods)
        core = Core(w, G, rng)
        errs.extend(('scale', x) for x in core.scale_errors)
        if planted is not None:
            if len(cag) != n:
                tally.inst -= 1
                tally.skipped += 1
                return
            B0 = [sum(1 << g for g in b) for b in planted]
            if core.raw.state_errors(B0):
                tally.inst -= 1
                tally.skipped += 1
                return
        elif start:
            B0 = random_regular_state(core, rng, start)
        else:
            B0 = greedy_state(core, rng)
        tally.cores += 1
        Xc, e2, rounds = run_core(core, B0, rng, var, st, first=first)
        errs.extend(e2)
        tally.rounds += rounds
        tally.maxrounds = max(tally.maxrounds, rounds)
        if Xc is not None:
            have = True
            for i, bm in zip(cag, Xc):
                X[i] = set(goods_of(bm))
    if have:
        tally.splits += 1
        if not is_complete(X, m):
            errs.append(('efx', 'the final allocation is not complete'))
        elif not is_efx0(v, X):
            errs.append(('efx', 'the final allocation is not EFX0 for the original values'))
    if errs:
        def lines():
            r = [f'original instance: n = {n}, m = {m}, values {v}', f'seed {seed}']
            if core:
                r += ['core after reduction and perturbation, with the start state:'] + core.describe(B0)
            return r
        tally.add(errs, (len(cag) if cag else n) * 100 + m, lines)


# ============================================================================================ G. generators
def gen_general(rng, nmax=10):
    """General instances: small integer values with ties and zeros, 0 to 4 positive goods per agent, copies of
    valuations and shared tops."""
    n = rng.randint(2, nmax)
    m = rng.randint(max(2, n - 1), 3 * n)
    hi = rng.choice([2, 3, 5, 9, 12, 30])
    v = []
    for i in range(n):
        if i and rng.randrange(3) == 0:
            vi = dict(v[rng.randrange(i)])
            if rng.randrange(2) and vi and m > 1:               # move one value to another good
                g = rng.choice(sorted(vi))
                h = rng.randrange(m)
                if h not in vi:
                    vi[h] = vi.pop(g)
        else:
            k = min(m, rng.choice([3, 4, 4, 4]) if rng.randrange(8) else rng.randint(0, 4))
            vi = {g: rng.randint(1, hi) for g in rng.sample(range(m), k)}
        v.append(vi)
    return v, n, m


def class_values(rng, k, cls, hi):
    """values a > b > c (> d) of a critical agent. cls 1: mild, 2: a > b + c, 3: mild and a > b + c,
    4: locked, 0: any."""
    for _ in range(300):
        x = sorted(rng.sample(range(1, hi + 1), k), reverse=True)
        a, b, c = x[:3]
        d = x[3] if k == 4 else 0
        if a >= b + c + d:
            continue
        if k == 4:
            if cls in (1, 3) and not b < c + d < a:
                continue
            if cls in (2, 3) and a <= b + c:
                continue
            if cls == 4 and not (a < b + d and a + d < b + c):
                continue
        return x
    return None


def gen_structured(rng, nmax=10):
    """Critical agents on a small set of goods: many mild agents, shared tops, shared lower goods."""
    n = rng.randint(2, nmax)
    m = rng.randint(max(4, n), max(5, min(3 * n, n + 8)))
    tops = rng.sample(range(m), max(1, min(m, rng.randint(1, max(1, n // 2)))))
    v = []
    for i in range(n):
        if i and rng.randrange(4) == 0:
            j = rng.randrange(i)
            vi = dict(v[j])
            gs = sorted(vi, key=lambda g: -vi[g])
            x = class_values(rng, len(gs), rng.choice([0, 1, 1, 3, 4]), rng.choice([12, 40]))
            if x:
                if rng.randrange(2):
                    gs[1:] = rng.sample(gs[1:], len(gs) - 1)
                vi = dict(zip(gs, x))
            v.append(vi)
            continue
        k = 4 if rng.randrange(6) else 3
        cls = rng.choice([0, 1, 1, 1, 3, 3, 2, 4])
        x = class_values(rng, k, cls, rng.choice([12, 40]))
        if x is None:
            x = class_values(rng, k, 0, 40)
        top = rng.choice(tops) if rng.randrange(4) else rng.randrange(m)
        rest = rng.sample([g for g in range(m) if g != top], k - 1)
        v.append(dict(zip([top] + rest, x)))
    return v, n, m


def plant(rng, maxp):
    """A planted state: p nodes n_t (lazy or soft) with their agents z_t around a small pile, and between two
    nodes a chain of frozen agents, agents of S and soft agents, so that Section 7 has something to do.
    Returns (v, n, m, bases) or None. The state is tested for regularity by the caller."""
    p = rng.randint(1, maxp)
    cnt = [0]

    def G():
        cnt[0] += 1
        return cnt[0] - 1

    rows = []                                          # [a, b, c, d or None, class, base]
    t = [G() for _ in range(p)]
    pile = [G() for _ in range(rng.randint(1, 4))]
    nodes = []
    for i in range(p):
        if rng.randrange(3):
            nodes.append(('lazy', G(), G()))
        else:
            nodes.append(('soft', G()))
    anyg = list(pile)
    for nd in nodes:
        anyg.extend(nd[1:])
    P1 = lambda: rng.choice(pile)
    ANY = lambda: rng.choice(anyg)
    bz = [None] * p
    for i in range(p):
        nd = nodes[i]
        frm = rng.choice(nd[1:])
        ty = rng.randrange(10)
        for lp in range(3):
            if ty < 4:                                 # a frozen agent x and an agent of S behind it
                ax, u = G(), G()
                h, g, g2 = frm, P1(), P1()
                if rng.randrange(3) == 0 and lp == 0 and nd[0] == 'lazy':
                    g = nd[1] + nd[2] - frm
                x = [ax, h, g, g2] if rng.randrange(2) else [ax, g, h, g2]
                if rng.randrange(4) == 0:
                    x[3] = None
                rows.append(x + [rng.choice([2, 0]), [ax]])
                o = [ax, u, P1() if rng.randrange(3) else G(), P1() if rng.randrange(2) else None, 0, [u]]
                rows.append(o)
                anyg.append(u)
                frm = u
                ty = rng.randrange(4) if rng.randrange(2) else 9
            elif ty < 7:                               # a landing on a soft agent
                tt = G() if rng.randrange(3) else rng.choice(t)
                b = G()
                g = P1()
                s = [tt, b, frm, g] if rng.randrange(2) else [tt, b, g, frm]
                rows.append(s + [1, [b]])
                if tt not in t:
                    rows.append([tt, ANY() if rng.randrange(3) else G(), P1(), P1() if rng.randrange(2) else G(),
                                 1, [tt]])
                anyg.append(b)
                frm = b
                ty = 9 if rng.randrange(3) else 4
            else:
                break
        bz[(i + 1) % p] = frm
    for j in range(p):
        c1, d1 = P1(), (P1() if rng.randrange(3) else ANY())
        if rng.randrange(3) == 0:
            c1 = ANY()
        rows.append([t[j], bz[j], c1, d1, 3 if rng.randrange(3) else 1, [t[j]]])
        nd = nodes[j]
        if nd[0] == 'lazy':
            b = ANY() if rng.randrange(2) else rng.choice(t)
            if rng.randrange(3) == 0:
                b = G()
            rows.append([t[j], b, nd[1], nd[2], 1, [nd[1], nd[2]]])
        else:
            rows.append([t[j], nd[1], ANY(), ANY(), 1, [nd[1]]])
    n, m = len(rows), cnt[0]
    if n > 20 or m > 60:
        return None
    v, bases = [], []
    for a, b, c, d, cls, base in rows:
        gs = [a, b, c] + ([d] if d is not None else [])
        if len(set(gs)) != len(gs):
            return None
        x = class_values(rng, len(gs), cls if len(gs) == 4 else 0, rng.choice([40, 400]))
        if x is None:
            return None
        v.append(dict(zip(gs, x)))
        bases.append(base)
    return v, n, m, bases


def mutate(rng, item):
    """a small random change of a planted instance and its state (values, goods of agents, one base)"""
    v, n, m, bases = item
    v = [dict(x) for x in v]
    bases = [list(b) for b in bases]
    for _ in range(rng.randint(1, 3)):
        i = rng.randrange(n)
        s = sorted(v[i])
        q = rng.randrange(8)
        if q < 3:
            v[i][rng.choice(s)] = rng.randint(1, rng.choice([40, 400]))
        elif q < 6:
            g, h = rng.choice(s), rng.randrange(m)
            if h in v[i]:
                v[i][g], v[i][h] = v[i][h], v[i][g]
            else:
                v[i][h] = v[i].pop(g)
                if g in bases[i]:
                    if any(h in b for b in bases):
                        return None
                    bases[i] = [h if y == g else y for y in bases[i]]
        elif q == 6:
            others = {y for j, b in enumerate(bases) if j != i for y in b}
            free = [g for g in s if g not in others]
            k = rng.randint(0, min(2, len(free)))
            bases[i] = rng.sample(free, k)
        elif n < 14 and m < 50:
            g = rng.choice(s)
            vi = dict(v[i])
            vi[m] = vi.pop(g)
            v.append(vi)
            bases.append([m])
            n, m = n + 1, m + 1
    for vi in v:
        if len(set(vi.values())) != len(vi):
            return None
        tot = sum(vi.values())
        if any(2 * x >= tot for x in vi.values()):
            return None
    return v, n, m, bases


# ============================================================================================ H. the sections
BR = Counter()            # branches and claims counted over all runs of the algorithm as stated
POOL = {}                 # branch -> planted items whose first round reaches it (filled by [PLANT])
FINDINGS = []             # (section, lines) for the smallest failing instance of a section
NONE = frozenset()


def report(tally, text, name):
    """one line for a batch of runs of the algorithm as stated"""
    check(tally.total() == 0, text)
    if tally.total():
        for e, c in tally.errs.most_common(8):
            out(f'      {c} x {e}')
        FINDINGS.append((name, tally.worst[1]))


def sec_readings():
    out('[READ] choices made where the text leaves a choice (details in the header of this file)')
    for line in ['R1 chains: "a fixed order of the agents" is the order of the indices',
                 'R2 case 6 with D = {g1, g2}: g1 is a random good of D',
                 'R3 4.2: shields in increasing order of the agents; one arc is chosen at random if there are several',
                 'R4 n_t, m_1 and the order of loading are random',
                 'R5 (E4): "inside a base that stays the same" means strictly inside',
                 'R6 7.3: nodes on the path are ordered main, agents landed on, next main, ...',
                 'R7 s(y) for a frozen y: n_t for z_t, otherwise the needing agent with the smallest index',
                 'R8 Lemma 3.3 is searched as in its proof (minimal edge inside J that is hard for somebody)',
                 'R9 3.5: the agent that takes J is a random one of those allowed']:
        out('  ' + line)


def sec_general(K=7000, K2=3000):
    out('[GEN] general random instances, end to end (seed 101): reduction 1.1, perturbation, rounds, raw EFX0')
    rng = random.Random(101)
    T = Tally()
    for k in range(K):
        v, n, m = gen_general(rng)
        run_instance(v, n, m, 1010000 + k, NONE, BR, T)
    report(T, f'{T.inst} instances (n = 2..10, m up to 3n, integer values with ties and zeros, at most 4 positive '
              f'goods per agent, copies and shared tops), start = the state of "Regular states exist": '
              f'{T.cores} have a core after the reduction, {T.rounds} rounds (at most {T.maxrounds} per instance), '
              f'every round passes the independent checks, {T.splits} final allocations are complete and EFX0 for '
              f'the original values (raw definition)', 'GEN')
    T = Tally()
    for k in range(K2):
        v, n, m = gen_general(rng)
        run_instance(v, n, m, 1020000 + k, NONE, BR, T, start=1 + k % 12)
    report(T, f'{T.inst} further instances, start = a random regular state that is not greedy (1 to 12 random '
              f'changes of bases): {T.cores} cores, {T.rounds} rounds (at most {T.maxrounds}), all checks pass, '
              f'{T.splits} allocations EFX0 for the original values', 'GEN')


def sec_struct(K=9000, K2=9000):
    out('[STR] critical agents with shared tops and shared lower goods (seed 202)')
    rng = random.Random(202)
    T = Tally()
    for k in range(K):
        v, n, m = gen_structured(rng)
        run_instance(v, n, m, 2020000 + k, NONE, BR, T)
    report(T, f'{T.inst} instances (n = 2..10, many mild and locked agents, few tops), greedy start: '
              f'{T.rounds} rounds (at most {T.maxrounds}), all checks pass, {T.splits} allocations EFX0 (raw)', 'STR')
    T = Tally()
    for k in range(K2):
        v, n, m = gen_structured(rng)
        run_instance(v, n, m, 2030000 + k, NONE, BR, T, start=2 + k % 25)
    report(T, f'{T.inst} instances, start = a random regular state (2 to 26 random changes of bases): '
              f'{T.rounds} rounds (at most {T.maxrounds}), all checks pass, {T.splits} allocations EFX0 (raw)', 'STR')


def fuzz(rng, count, st, tally, pool, seen, seed0, items=()):
    """Planted states and their mutations. A pool keeps, for every branch, items whose FIRST round reaches it;
    branches that were seen rarely are mutated more often. count runs, deterministic."""
    k = 0
    todo = list(items)
    while k < count:
        if todo:
            it = todo.pop()
        elif not pool or rng.randrange(20) == 0:
            it = plant(rng, rng.randint(2, 6))
        else:
            keys = sorted(pool)
            if rng.randrange(3):
                key = max(keys, key=lambda q: (rng.randrange(1000000) // (1 + seen[q]), q))
            else:
                key = rng.choice(keys)
            it = mutate(rng, rng.choice(pool[key])[:4])
        if not it:
            continue
        for r in range(2):
            first = set()
            before = tally.inst
            run_instance(it[0], it[1], it[2], seed0 + k, NONE, st, tally, planted=it[3], first=first)
            if tally.inst == before:
                break
            for e in sorted(first):
                seen[e] += 1
                lst = pool.setdefault(e, [])
                if len(lst) < 30:
                    lst.append(it[:4] + (seed0 + k,))
                elif rng.randrange(4) == 0:
                    lst[rng.randrange(30)] = it[:4] + (seed0 + k,)
            k += 1


def sec_plant(count=38000):
    out('[PLANT] planted regular states (nodes, agents z_t, frozen agents, agents of S, soft agents around a small '
        'pile) and mutations of them (seed 303)')
    T = Tally()
    seen = Counter()
    rng = random.Random(303)
    for v, b, seed in CORPUS:
        it = (v, len(v), 1 + max(g for vi in v for g in vi), b)
        for sd in (seed, seed + 3030000, seed + 3031000):
            first = set()
            run_instance(it[0], it[1], it[2], sd, NONE, BR, T, planted=b, first=first)
            for e in sorted(first):
                seen[e] += 1
                if len(POOL.setdefault(e, [])) < 30:
                    POOL[e].append(it + (sd,))
    n0, r0 = T.inst, T.rounds
    fuzz(rng, count, BR, T, POOL, seen, 3040000)
    report(T, f'{n0} runs of the {len(CORPUS)} stored states (three seeds each, {r0} rounds) and '
              f'{T.inst - n0} runs of planted and mutated states (n up to 20): {T.rounds} rounds in all (at most '
              f'{T.maxrounds} per instance), every round passes the independent checks, {T.splits} allocations '
              f'EFX0 for the original values (raw)', 'PLANT')
    out(f'  info: {T.skipped} planted or mutated states were not regular and were skipped')


EXPECTED = [
    ('3.5 easy cases', [
        'round ends: 3.5: nobody is live',
        'round ends: 3.5: a live free agent with an empty base',
        '3.5: a soft agent takes a good from the agent with the empty base',
        'round ends: 3.5: S and U are empty']),
    ('single-exchange improvements', [
        'round ends: Lemma 3.2 (own improvement)',
        'round ends: cycle of successors of frozen agents',
        'round ends: Lemma 3.3 (hard edge in J)',
        'round ends: 3.4(c) cycle of children, all locked',
        'round ends: 3.4(c) cycle of children, not all locked',
        'round ends: 4.2: own edge of the main in its zone (Step 1)',
        'round ends: 4.2: own edge of the main in its zone (Step 2)',
        'round ends: Lemma 5.1 (cycle of s through S)']),
    ('Lemma 4.2', [
        '4.2(a) in Step 1', '4.2(b) in Step 1', '4.2(a) in Step 2', '4.2(b) in Step 2',
        '4.2(a) in Section 7', '4.2(b) in Section 7',
        '4.2 shield: a good of K_j',
        '4.2 shield: the good g of a bundle B_y + g with K_j = B_y',
        'round ends: valid split in Step 1', 'round ends: valid split in Step 2',
        'round ends: valid split in Section 7']),
    ('loading, Steps 0 to 2', [
        'Step 0: a commit is loaded', 'Step 1: root arc', 'Step 1: path arc',
        'Step 2, first case: landing on j with K_j in Y (6.3)',
        'Step 2, second case: hard root arc inside Y (v becomes lazy and committed)',
        'Step 2, third case: loaded with a hard arc, root arc',
        'Step 2, third case: loaded with a hard arc, path arc',
        'Step 2, third case: loaded with a landing, root arc',
        'Step 2, third case: loaded with a landing, path arc']),
    ('Lemma 6.3 and Lemma 6.4', [
        '6.3 (h1): head and whole leg',
        '6.3 (h1): only the cycle, the leg returns to u',
        '6.3 (h1): only the cycle, the leg ends at an agent it lands on',
        '6.3 (h2, b in the pile (case 5)): head and whole leg',
        '6.3 (h2, b in the pile (case 5)): only the cycle, the leg returns to u',
        '6.3 (h2, b in the pile (case 5)): only the cycle, the leg ends at an agent it lands on',
        '6.3 (h2, b held by the last giver (case 6)): head and whole leg',
        '6.3 (h2, b held by the last giver (case 6)): only the cycle, the leg returns to u',
        '6.3 (h2, b held by the last giver (case 6)): only the cycle, the leg ends at an agent it lands on',
        '6.3 with a cheap leg (last giver released)',
        '6.4, b in the pile (case 5)',
        '6.4, b held by the last giver (case 6)']),
    ('Section 7, the path', [
        'path: a loaded main', 'path: a lazy main that is not loaded', 'path: full leg of a loaded main',
        'case 1', 'case 2', 'case 3', 'case 4', 'case 5', 'case 5: direct leg (cheap)', 'case 6',
        'case 6: empty cost, full leg',
        'case 6: two goods in the cost, 4.2(b) for g1, the arc is replaced',
        'case 6: two goods in the cost, 4.2(a), g1 is held in the zone of v',
        'release of an agent of S', 'release of a soft agent',
        'path: 1 leg(s) and going on', 'path: 2 leg(s) and going on', 'path: 3 leg(s) and going on',
        'path: 4 or more legs and going on']),
    ('Lemma 7.2 and Lemma 7.3', [
        '7.2 closing: case 4, direct full leg to a node on the path',
        '7.2 closing: the leg lands on an agent on the path',
        '7.2 closing: the leg lands on its own end (loaded main)',
        '7.2 closing: the leg lands on its own end (case 6)',
        '7.2 closing: the end of the leg is on the path (loaded main)',
        '7.2 closing: the end of the leg is on the path (case 6)',
        '7.2: cycle of 1 leg(s)', '7.2: cycle of 2 leg(s)', '7.2: cycle of 3 leg(s)', '7.2: cycle of 4 or more legs',
        '7.2: the closing leg is cheap',
        '7.2: the cycle has a cheap leg before the closing leg',
        'carried out: full leg', 'carried out: cheap leg',
        '7.3 with p = v', '7.3 with p before v on the path']),
    ('rounds that end with the same Sigma', [
        'plateau: Step 2: new commit of a soft agent',
        'plateau: case 2: new commit of a lazy main',
        'plateau: Lemma 6.4',
        'plateau: Lemma 7.3 (case 3)']),
    ('ends of rounds in Sections 6 and 7', [
        'round ends: Step 2: new commit of a soft agent',
        'round ends: case 2: new commit of a lazy main',
        'round ends: Lemma 6.3 (h1)', 'round ends: Lemma 6.3 (h2)', 'round ends: Lemma 6.4',
        'round ends: Lemma 7.2 (closing)', 'round ends: Lemma 7.3 (case 3)']),
]


def sec_branches():
    out('[BRANCH] how often each branch of the text occurred in [GEN], [STR], [PLANT] (algorithm as stated)')
    never = []
    known = set()
    for title, keys in EXPECTED:
        out(f'  {title}:')
        for k in keys:
            known.add(k)
            out(f'    {BR[k]:9d}  {k}' + ('      <-- NEVER REACHED' if not BR[k] else ''))
            if not BR[k]:
                never.append(k)
    other = [k for k in sorted(BR) if k not in known and not k.startswith('claim tested: ') and k != 'Lemma 3.1 checked']
    for k in other:
        out(f'    {BR[k]:9d}  {k}   (not in the list of expected branches)')
    out(f'  exchanges tested against (E1)-(E5) of Lemma 3.1: {BR["Lemma 3.1 checked"]}')
    out('  intermediate claims of the text, number of tests (a false claim would be a failure above):')
    for k in sorted(BR):
        if k.startswith('claim tested: '):
            out(f'    {BR[k]:9d}  {k[14:]}')
    if never:
        out(f'  NEVER REACHED ({len(never)} branches; they are not tested by this script):')
        for k in never:
            out(f'    - {k}')
    else:
        out('  every listed branch was reached at least once')
    check(not other, 'every counted branch is in the list of expected branches')


VAR_SOURCES = {
    'noshield': ['4.2 shield: a good of K_j', '4.2 shield: the good g of a bundle B_y + g with K_j = B_y'],
    'easy_nosoft': [],
    'no_return': ['release of an agent of S', 'release of a soft agent'],
    'direct_full': ['case 5', 'case 5: direct leg (cheap)'],
    'skip_case3': ['case 3'],
    'lazy_holds': ['release of an agent of S', 'release of a soft agent'],
    'skip_33': [],
}


def sec_variants(K=1200, reps=3):
    out('[VAR] broken variants: the same harness with one wrong rule; the independent checks must object')
    for name, text in VARIANTS:
        var = frozenset([name])
        st = Counter()
        T = Tally()
        rng = random.Random(404)
        for k in range(K):
            v, n, m = gen_structured(rng) if k % 2 else gen_general(rng)
            run_instance(v, n, m, 4040000 + k, var, st, T, start=(k % 5) * 3)
        items = []
        for key in VAR_SOURCES[name]:
            items.extend(POOL.get(key, []))
        for rep in range(reps):
            for k, it in enumerate(items):                 # first the seed with which the branch was reached
                run_instance(it[0], it[1], it[2], it[4] + 7777 * rep, var, st, T, planted=it[3])
        ind = T.independent()
        kinds = ', '.join(f'{c} {k}' for k, c in sorted(T.kinds.items()) if k in INDEP)
        own = sum(c for k, c in T.kinds.items() if k not in INDEP)
        check(ind > 0, f'variant "{name}" ({text}): {T.inst} runs, the independent checks report {ind} failures '
                       f'({kinds if kinds else "none"}); {own} more reports come from the claims and stops of the '
                       f'algorithm itself' + ('' if ind else ' -- VARIANT NOT CAUGHT'))
        if T.errs:
            ex = [e for e in T.errs if e.split(':')[0] in INDEP]
            if ex:
                out(f'      example: {sorted(ex, key=lambda e: -T.errs[e])[0][:230]}')


def sec_exhaustive(n_solve=3000):
    out('[EXH] raw exhaustive search, independent of the proof: n = 3, m = 5, values in {0, 1, 2}')
    m = 5
    vals = [u for u in itertools.product(range(3), repeat=m) if sum(1 for x in u if x) <= 4]
    allocs = list(itertools.product(range(3), repeat=m))               # allocs[k][g] = the agent that gets good g
    bundles = [[[g for g in range(m) if al[g] == p] for p in range(3)] for al in allocs]
    # OK[p][u]: bit k is set iff an agent with valuation u in position p satisfies the raw EFX0 inequalities in
    # allocation k, that is v(X_p) >= v(X_j minus h) for both other positions j and every h in X_j
    OK = [[0] * len(vals) for _ in range(3)]
    for ui, u in enumerate(vals):
        for k, X in enumerate(bundles):
            for p in range(3):
                own = sum(u[g] for g in X[p])
                good = True
                for j in range(3):
                    if j != p:
                        tot = sum(u[g] for g in X[j])
                        for h in X[j]:
                            if tot - u[h] > own:
                                good = False
                if good:
                    OK[p][ui] |= 1 << k
    N = len(vals)
    dicts = [{g: x for g, x in enumerate(u) if x} for u in vals]
    sets = [[set(B) for B in X] for X in bundles]
    count, none, witness_bad = 0, [], 0
    OK0, OK1, OK2 = OK
    for i in range(N):
        a = OK0[i]
        for j in range(i, N):
            ab = a & OK1[j]
            for k in range(j, N):
                w = ab & OK2[k]
                count += 1
                if not w:
                    none.append((i, j, k))
                elif not is_efx0((dicts[i], dicts[j], dicts[k]), sets[(w & -w).bit_length() - 1]):
                    witness_bad += 1
    for i, j, k in none[:5]:
        out(f'      no EFX0 allocation: {vals[i]}, {vals[j]}, {vals[k]}')
    check(N == 211 and count == N * (N + 1) * (N + 2) // 6 and not none and not witness_bad,
          f'every instance with 3 agents, 5 goods, values in {{0, 1, 2}} and at most 4 positive values per agent has '
          f'an EFX0 allocation: {N} valuations, {count} instances up to permutation of the agents (multisets of 3 '
          f'valuations), all 243 allocations tested by tables of the raw inequalities; the allocation found is '
          f'checked again by is_efx0 in every instance')
    rng = random.Random(66)
    T = Tally()
    st = Counter()
    for k in range(n_solve):
        v = [dicts[rng.randrange(N)] for _ in range(3)]
        run_instance(v, 3, m, 6060000 + k, NONE, st, T)
    report(T, f'{n_solve} random instances of this family through the algorithm: {T.cores} have a core after the '
              f'reduction, {T.rounds} rounds, all checks pass, {T.splits} allocations EFX0 (raw)', 'EXH')


def sec_paper():
    out('[PAPER] the fixed instance with 6 agents and 12 goods')
    v = [{0: 9, 1: 7, 2: 4, 3: 3}, {1: 9, 0: 8, 3: 5, 2: 2}, {2: 9, 3: 8, 0: 6, 1: 5}, {3: 6, 4: 9, 5: 7, 6: 4},
         {4: 8, 5: 9, 7: 3, 8: 2}, {6: 9, 9: 8, 10: 5, 11: 3}]
    n, m = 6, 12
    given = [{0}, {1}, {2}, {3, 4}, {5, 7, 8}, {6, 9, 10, 11}]
    check(is_complete(given, m) and is_efx0(v, given),
          'the allocation {g0}, {g1}, {g2}, {g3,g4}, {g5,g7,g8}, {g6,g9,g10,g11} is complete and EFX0 for this '
          'instance, by the raw definition')
    partial, cag, cgoods, last = reduce(v, n, m)
    out(f'  reduction 1.1: agents deleted with their bundles: '
        + (', '.join(f'agent {i} gets {sorted(partial[i])}' for i in range(n) if i not in cag) or 'none')
        + f'; core agents {cag}, core goods {cgoods}')
    X = [set(b) for b in partial]
    ok = True
    if cag:
        w, perr = [], []
        for i in cag:
            wi, pe = perturb_checked(v[i], [g for g in cgoods if v[i].get(g, 0) > 0])
            w.append(wi)
            perr += pe
        rng = random.Random(7)
        core = Core(w, sum(1 << g for g in cgoods), None)
        B0 = greedy_state(core, rng)
        trace = []
        Xc, errs, rounds = run_core(core, B0, rng, NONE, Counter(), trace=trace)
        names = [('mild' if a.mild else 'not mild') + (', locked' if a.locked else '') for a in core.ags]
        out('  perturbed values v\' = 16 v + 2^r and classes: '
            + '; '.join(f'agent {i}: {w[k]} ({names[k]})' for k, i in enumerate(cag)))
        out('  start state (bases): ' + ', '.join(f'agent {i}: {goods_of(B0[k])}' for k, i in enumerate(cag)))
        for r, (key, why, bases) in enumerate(trace):
            out(f'  round {r + 1}: key (Sigma, |C|, -Lambda) = {key}, bases {bases}, the round ends with: {why}')
        ok = not perr and not errs and not core.scale_errors and Xc is not None
        check([k for k, _, _ in trace] == [(22, 0, 0), (25, 0, 0), (30, 0, 0), (33, 0, 0), (34, 0, 0)],
              'the keys of the five rounds are the expected ones')
        if Xc is not None:
            for i, bm in zip(cag, Xc):
                X[i] = set(goods_of(bm))
        check(ok, f'the algorithm needs {rounds} round(s) on the core; every round passes the independent checks'
              + ('' if ok else f' -- {errs[:3]} {perr[:3]}'))
    out('  final allocation: ' + ', '.join('{' + ','.join(f'g{g}' for g in sorted(b)) + '}' for b in X))
    check(ok and is_complete(X, m) and is_efx0(v, X),
          'the final allocation of the algorithm is complete and EFX0 for the original values (raw definition)'
          + ('; it is the allocation given above' if X == given else '; it differs from the allocation given above'))


def sec_paper_numbers():
    """The other numbers that the paper prints: the examples of the Introduction and of Section 3, and the appendix on related work."""
    out('[PAPER2] the example of the Introduction and the numbers of the appendix on related work')
    # Introduction: values 8, 4, 3, 2 for a, b, c, d; the agent holds {a}; the other bundle is {b, c, d, g}, v(g) = 0.
    val = {'a': 8, 'b': 4, 'c': 3, 'd': 2, 'g': 0}
    own = val['a']
    other = ['b', 'c', 'd', 'g']
    rest = {h: sum(val[x] for x in other if x != h) for h in other}
    check(max(rest[h] for h in 'bcd') == 7 and all(rest[h] <= own for h in 'bcd') and rest['g'] == 9 > own,
          'Introduction: removing b, c or d leaves at most 7 <= 8, so EFX holds; removing g leaves 9 > 8, so EFX0 '
          'fails')
    v = [{0: 9, 1: 7, 2: 4, 3: 3}, {1: 9, 0: 8, 3: 5, 2: 2}, {2: 9, 3: 8, 0: 6, 1: 5}, {3: 6, 4: 9, 5: 7, 6: 4},
         {4: 8, 5: 9, 7: 3, 8: 2}, {6: 9, 9: 8, 10: 5, 11: 3}]
    X = [{0}, {1}, {2}, {3, 4}, {5, 7, 8}, {6, 9, 10, 11}]
    val_of = lambda i, B: sum(v[i].get(g, 0) for g in B)
    check(len(v) == 6 and len(set().union(*[set(d) for d in v])) == 12 and all(len(d) == 4 for d in v)
          and len({tuple(sorted(d.items())) for d in v}) == 6,
          'Appendix: 6 agents, 12 goods, every agent values exactly four goods, six different valuations')
    check([val_of(i, X[i]) for i in (3, 4, 5)] == [15, 14, 25] and v[2][3] == 8 < 9
          and val_of(3, X[4]) == 7 and val_of(3, X[5]) == 4 and val_of(4, X[3]) == 8,
          'Appendix: the bundles of agents 3, 4, 5 are worth 15, 14, 25 to their owners; agent 2 values g3 at 8 < 9; '
          'agent 3 values the bundles of agents 4 and 5 at 7 and 4; agent 4 values the bundle of agent 3 at 8')
    check(v[0][1] == v[0][2] + v[0][3] == 7, 'Appendix: agent 0 has 7 = 4 + 3, so its subset sums are not distinct')
    # Remark on the explicit perturbation v' = 16 v + 2^j, goods numbered in increasing order of their index.
    kinds, distinct = [], True
    for d in v:
        goods = sorted(d)
        w = {g: 16 * d[g] + (1 << j) for j, g in enumerate(goods)}
        sums = {sum(w[g] for k, g in enumerate(goods) if mask >> k & 1) for mask in range(16)}
        distinct = distinct and len(sums) == 16
        a_, b_, c_, d_ = sorted(w.values(), reverse=True)
        mild = b_ < c_ + d_ < a_
        locked = a_ < b_ + d_ and a_ + d_ < b_ + c_
        kinds.append((mild, locked))
    check(distinct, "Remark on the perturbation: after v' = 16 v + 2^j all 16 subset sums of every agent are distinct")
    check(kinds == [(True, False), (False, True), (False, True), (False, False), (False, False), (True, True)],
          'Appendix, third column of the table: agent 0 mild, agents 1 and 2 locked, agents 3 and 4 neither, '
          'agent 5 mild and locked (perturbed values)')


def sec_two_agents():
    """The example with two agents at the end of Section 3, by brute force from the definitions."""
    v = [{'a': 10, 'b': 6, 'c': 5, 'd': 2}, {'a': 11, 'b': 6, 'c': 4, 'd': 3}]
    worth = lambda i, X: sum(v[i][g] for g in X)
    sets = [frozenset(g for k, g in enumerate('abcd') if x >> k & 1) for x in range(16)]

    def edges(i, B):
        over = [X for X in sets if not X & B and worth(i, X) > worth(i, B)]
        return {X for X in over if not any(Y < X for Y in over)}

    def splits(P):
        """the bundles of all valid splits of the state P"""
        rest = [g for g in 'abcd' if g not in P[0] | P[1]]
        found = []
        for x in range(1 << len(rest)):
            X = [P[0] | {g for k, g in enumerate(rest) if x >> k & 1}, P[1] | {g for k, g in enumerate(rest) if not x >> k & 1}]
            if not any(T < X[1 - i] for i in range(2) for T in edges(i, P[i])):
                found.append(X)
        return found

    F = frozenset
    old, new = [F('a'), F('cd')], [F('b'), F('a')]
    check(all(len({worth(i, X) for X in sets}) == 16 and v[i]['a'] < worth(i, 'bcd') for i in range(2)),
          'Example with two agents: both agents are critical and have distinct subset sums')
    check(all(v[i]['b'] < worth(i, 'cd') < v[i]['a'] for i in range(2)) and worth(1, 'bc') < v[1]['a']
          and worth(0, 'bc') > v[0]['a'], 'Example with two agents: both agents are mild, only agent 2 is light')
    check(edges(0, old[0]) == {F('bc')} and edges(1, old[1]) == {F('a')} and splits(old) == [],
          'Example with two agents: the edges in the first state are {b,c} and {a}, and there is no valid split')
    check(edges(1, new[1]) == {F('bcd')} and [F('bcd'), F('a')] in splits(new) and all(
        worth(i, X[i]) >= worth(i, X[1 - i] - {h}) for X in [[F('bcd'), F('a')]] for i in range(2) for h in X[1 - i]),
          'Example with two agents: after the exchange agent 2 has the only edge {b,c,d}, and {b,c,d}, {a} is a valid split and EFX0')


def sec_findings():
    if not FINDINGS:
        return
    out('[FINDINGS] *** THE ALGORITHM AS STATED FAILED A CHECK *** smallest failing instance of each section')
    for name, lines in FINDINGS:
        out(f'  section [{name}]:')
        for x in lines:
            out('    ' + x)


SECTIONS = [sec_readings, sec_paper, sec_paper_numbers, sec_two_agents, sec_general, sec_struct, sec_plant, sec_branches, sec_variants, sec_exhaustive,
            sec_findings]


def main(sections=None):
    """Run the sections; return 0 iff every check passed."""
    t0 = time.time()
    for sec in (SECTIONS if sections is None else sections):
        t1 = time.time()
        try:
            sec()
        except Exception as e:                       # a failed assert is a failed check
            tb = traceback.extract_tb(e.__traceback__)[-1]
            check(False, f'{sec.__name__} stopped: {type(e).__name__} {e} (line {tb.lineno}: {tb.line})')
        if sec not in (sec_readings, sec_findings):
            out(f'  ({time.time() - t1:.0f} s)')
    out(f'{len(FAILS)} failure(s); {time.time() - t0:.0f} s')
    return 1 if FAILS else 0


# Stored planted states (values, bases, seed) that reach rare branches in their first round with this seed. They
# were found by the generator of [PLANT] in longer runs; each is tested for regularity like every other state.
CORPUS_RAW = [
    ([((11, 40), (12, 25), (9, 18), (3, 10)), ((11, 306), (0, 152), (3, 137), (13, 22)), ((0, 28), (12, 24), (5,
     14), (15, 11)), ((0, 31), (1, 17), (5, 15), (6, 13)), ((1, 346), (6, 187), (3, 126), (4, 112)), ((1, 173), (0,
     90), (13, 65), (8, 47)), ((2, 399), (8, 352), (3, 225), (4, 134)), ((2, 294), (15, 114), (9, 99), (10, 96))],
     [[12], [11], [0], [5, 6], [1], [13, 8], [2], [9, 10]], 369454),
    ([((11, 40), (12, 25), (9, 18), (3, 10)), ((11, 306), (0, 152), (3, 137), (13, 23)), ((0, 28), (12, 24), (6,
     14), (15, 11)), ((0, 31), (1, 17), (14, 15), (6, 13)), ((1, 346), (6, 187), (3, 126), (4, 112)), ((1, 173),
     (14, 90), (13, 65), (8, 47)), ((2, 399), (8, 352), (3, 225), (4, 134)), ((2, 294), (13, 114), (9, 99), (10,
     96))], [[12], [11], [0], [14, 6], [1], [8, 13], [2], [9, 10]], 369607),
    ([((11, 40), (12, 25), (9, 18), (3, 10)), ((11, 306), (0, 152), (3, 137), (13, 23)), ((0, 28), (12, 24), (5,
     14), (15, 11)), ((0, 31), (1, 17), (5, 15), (6, 10)), ((1, 346), (6, 187), (3, 126), (4, 112)), ((1, 173), (14,
     90), (13, 65), (8, 47)), ((2, 399), (8, 352), (3, 225), (4, 134)), ((2, 294), (15, 114), (9, 99), (10, 96))],
     [[12], [11], [0], [5, 6], [1], [8, 13], [2], [9, 10]], 368828),
    ([((0, 23), (4, 17), (3, 16), (1, 3)), ((8, 175), (5, 150), (2, 36), (6, 35)), ((1, 363), (4, 181), (3, 152),
     (6, 32)), ((0, 235), (4, 128), (5, 113), (2, 31)), ((1, 363), (8, 171), (2, 152), (4, 72))], [[0], [5, 2], [1],
     [4], [8]], 262745),
    ([((0, 23), (4, 17), (3, 16), (1, 3)), ((8, 175), (5, 150), (2, 36), (6, 18)), ((1, 363), (2, 181), (7, 152),
     (3, 41)), ((0, 235), (3, 137), (5, 128), (2, 97)), ((1, 286), (8, 210), (2, 152), (4, 72))], [[0], [2, 5], [1],
     [3], [8]], 305122),
    ([((0, 23), (3, 17), (4, 16), (1, 5)), ((8, 175), (2, 150), (5, 36), (6, 35)), ((1, 363), (5, 181), (0, 152),
     (7, 41)), ((0, 235), (3, 137), (2, 128), (5, 31)), ((1, 363), (8, 171), (4, 162), (2, 152))], [[0], [2, 5],
     [1], [3], [8]], 261396),
    ([((0, 30), (2, 17), (6, 16), (1, 2)), ((8, 175), (5, 150), (2, 49), (6, 35)), ((1, 363), (0, 229), (3, 173),
     (4, 152)), ((0, 235), (3, 137), (8, 128), (2, 12)), ((1, 373), (8, 171), (7, 152), (4, 72))], [[0], [2, 5],
     [1], [3], [8]], 297034),
    ([((0, 30), (6, 17), (2, 16), (7, 2)), ((8, 175), (5, 150), (2, 36), (6, 35)), ((1, 363), (5, 229), (3, 132),
     (8, 118)), ((0, 296), (3, 150), (1, 128), (5, 32)), ((1, 384), (8, 171), (7, 152), (6, 72)), ((1, 363), (9,
     229), (3, 132), (7, 118))], [[0], [2, 5], [1], [3], [8], [9]], 280172),
    ([((0, 32), (2, 17), (6, 16), (7, 2)), ((8, 175), (5, 150), (2, 36), (6, 16)), ((1, 363), (5, 229), (7, 158),
     (3, 132)), ((0, 304), (3, 150), (8, 128), (1, 32)), ((1, 384), (8, 171), (7, 152), (4, 72))], [[0], [2, 5],
     [1], [3], [8]], 365835),
    ([((0, 27), (11, 21), (12, 13), (4, 12)), ((0, 33), (11, 29), (6, 18), (12, 12)), ((1, 309), (6, 139), (4, 137),
     (5, 92)), ((1, 38), (3, 17), (8, 16), (9, 13)), ((2, 35), (9, 25), (5, 21), (4, 5)), ((2, 340), (0, 277), (10,
     213), (11, 90))], [[0], [6, 12], [1], [8, 9], [2], [11, 10]], 271760),
    ([((0, 27), (11, 24), (12, 13), (4, 12)), ((0, 37), (2, 29), (6, 18), (7, 12)), ((1, 309), (5, 139), (4, 137),
     (7, 92)), ((1, 38), (3, 17), (8, 16), (9, 10)), ((2, 27), (9, 25), (5, 21), (4, 5)), ((2, 340), (1, 277), (10,
     194), (11, 90))], [[0], [7, 6], [1], [8, 9], [2], [11, 10]], 361053),
    ([((0, 27), (11, 25), (12, 13), (4, 12)), ((0, 37), (2, 20), (6, 18), (7, 12)), ((1, 309), (7, 139), (5, 137),
     (4, 92)), ((1, 38), (3, 17), (8, 16), (9, 10)), ((2, 27), (9, 25), (5, 21), (4, 5)), ((2, 340), (8, 277), (10,
     194), (11, 90))], [[0], [6, 7], [1], [8, 9], [2], [11, 10]], 361312),
    ([((0, 23), (4, 17), (3, 16), (1, 3)), ((8, 191), (2, 156), (5, 54), (6, 35)), ((1, 363), (2, 181), (5, 152),
     (7, 41)), ((0, 235), (3, 137), (5, 128), (2, 31)), ((0, 364), (1, 363), (8, 171), (3, 72))], [[0], [2, 5], [1],
     [3], [8]], 350714),
    ([((0, 23), (3, 17), (4, 16), (1, 3)), ((8, 175), (5, 150), (2, 36), (6, 35)), ((1, 363), (4, 181), (3, 152),
     (6, 32)), ((0, 235), (3, 128), (5, 113), (2, 31)), ((1, 363), (8, 171), (2, 152), (4, 72))], [[0], [5, 2], [1],
     [3], [8]], 365097),
    ([((0, 23), (4, 17), (3, 16), (1, 3)), ((8, 191), (2, 156), (5, 36), (6, 35)), ((1, 363), (2, 181), (0, 152),
     (7, 41)), ((0, 235), (3, 137), (5, 128), (2, 31)), ((1, 363), (8, 171), (7, 152), (3, 72))], [[0], [2, 5], [1],
     [3], [8]], 361181),
    ([((0, 30), (4, 17), (7, 16), (3, 2)), ((0, 369), (1, 175), (5, 150), (6, 91)), ((1, 363), (3, 173), (2, 152),
     (5, 72)), ((1, 235), (7, 137), (6, 132), (5, 128))], [[0], [5, 6], [1], [7]], 290364),
    ([((0, 25), (4, 17), (7, 16), (5, 4)), ((0, 369), (1, 239), (6, 150), (5, 91)), ((1, 363), (6, 173), (3, 171),
     (2, 72)), ((1, 235), (7, 137), (5, 128), (6, 113))], [[0], [5, 6], [1], [7]], 303180),
    ([((0, 30), (4, 16), (7, 14), (3, 2)), ((0, 369), (1, 177), (5, 150), (6, 91)), ((1, 363), (3, 173), (2, 152),
     (5, 72)), ((1, 235), (7, 137), (5, 132), (6, 128))], [[0], [5, 6], [1], [7]], 361830),
    ([((0, 30), (8, 17), (7, 16), (1, 2)), ((0, 272), (8, 175), (2, 150), (5, 42)), ((1, 363), (4, 229), (3, 152),
     (2, 118)), ((0, 218), (3, 137), (5, 128), (6, 37)), ((1, 363), (8, 171), (2, 152), (3, 72))], [[0], [2, 5],
     [1], [3], [8]], 331552),
    ([((0, 33), (8, 17), (7, 16), (3, 2)), ((0, 187), (1, 175), (5, 150), (2, 26)), ((1, 363), (4, 229), (3, 167),
     (2, 152)), ((0, 235), (3, 137), (5, 128), (6, 37)), ((1, 363), (8, 183), (0, 152), (3, 83))], [[0], [2, 5],
     [1], [3], [8]], 348932),
    ([((0, 30), (7, 17), (8, 16), (3, 2)), ((0, 272), (1, 217), (2, 150), (5, 90)), ((1, 363), (4, 229), (3, 152),
     (2, 109)), ((0, 235), (3, 137), (5, 128), (6, 37)), ((1, 363), (8, 171), (3, 152), (2, 72))], [[0], [5, 2],
     [1], [3], [8]], 285748),
    ([((0, 38), (1, 26), (5, 22), (6, 12)), ((0, 19), (1, 10), (2, 8), (7, 4)), ((6, 19), (2, 10), (5, 8), (1, 4)),
     ((6, 19), (7, 10), (4, 8), (3, 4)), ((6, 19), (8, 10), (4, 8), (1, 4))], [[0], [1], [6], [7], [8]], 389888),
    ([((0, 38), (1, 26), (5, 16), (6, 12)), ((0, 19), (1, 10), (7, 8), (2, 4)), ((6, 19), (2, 10), (3, 8), (8, 6)),
     ((6, 19), (7, 10), (4, 8), (3, 4)), ((6, 19), (8, 10), (3, 8), (0, 4))], [[0], [1], [6], [7], [8]], 385534),
    ([((0, 38), (1, 26), (5, 16), (6, 12)), ((0, 19), (5, 10), (7, 8), (2, 5)), ((6, 19), (7, 10), (5, 8), (8, 4)),
     ((6, 19), (7, 10), (4, 8), (3, 4)), ((6, 19), (8, 10), (3, 8), (1, 4))], [[0], [5], [6], [7], [8]], 390273),
    ([((0, 30), (6, 17), (2, 16), (5, 8)), ((8, 175), (2, 150), (5, 36), (6, 35)), ((1, 363), (3, 229), (4, 173),
     (7, 152)), ((0, 259), (3, 137), (5, 128), (8, 3)), ((1, 363), (0, 216), (8, 171), (2, 38)), ((1, 363), (9,
     211), (2, 169), (8, 152)), ((1, 363), (10, 232), (9, 171), (2, 152))], [[0], [2, 5], [1], [3], [8], [9], [10]],
     325285),
    ([((0, 30), (2, 17), (7, 16), (6, 12)), ((8, 175), (2, 150), (5, 32), (7, 11)), ((1, 363), (5, 229), (8, 173),
     (7, 152)), ((0, 250), (3, 196), (5, 128), (8, 32)), ((1, 190), (3, 171), (8, 152), (2, 72)), ((0, 250), (9,
     138), (5, 128), (8, 32)), ((10, 250), (3, 196), (5, 128), (8, 32))], [[0], [2, 5], [1], [3], [8], [9], [10]],
     351021),
    ([((0, 30), (2, 17), (6, 16), (1, 12)), ((8, 175), (2, 150), (5, 32), (6, 11)), ((1, 363), (2, 229), (6, 173),
     (5, 152)), ((0, 250), (3, 138), (5, 128), (8, 32)), ((1, 363), (3, 171), (8, 152), (2, 72)), ((0, 250), (9,
     138), (5, 128), (8, 27)), ((0, 250), (3, 138), (10, 128), (8, 32))], [[0], [2, 5], [1], [3], [8], [9], [10]],
     303991),
    ([((0, 38), (5, 23), (4, 17), (6, 8)), ((8, 11), (5, 10), (3, 8), (6, 4)), ((9, 19), (5, 10), (2, 8), (1, 4)),
     ((0, 19), (7, 10), (6, 8), (3, 4)), ((9, 19), (8, 10), (7, 8), (1, 4)), ((9, 19), (8, 10), (6, 8), (3, 4))],
     [[0], [5], [2, 1], [6, 3], [8], [9]], 373980),
    ([((0, 38), (5, 23), (4, 17), (1, 15)), ((8, 11), (5, 10), (3, 8), (6, 4)), ((0, 19), (8, 10), (1, 8), (2, 4)),
     ((0, 19), (7, 10), (6, 8), (3, 4)), ((9, 18), (8, 10), (1, 8), (7, 4)), ((9, 19), (2, 10), (5, 8), (1, 4))],
     [[0], [5], [1, 2], [6, 3], [8], [9]], 357511),
    ([((0, 38), (5, 30), (9, 17), (4, 15)), ((8, 11), (5, 10), (3, 8), (6, 4)), ((9, 19), (8, 10), (2, 8), (1, 4)),
     ((0, 19), (1, 10), (3, 8), (6, 7)), ((9, 18), (8, 10), (7, 8), (1, 4)), ((9, 20), (6, 10), (4, 8), (2, 4))],
     [[0], [5], [2, 1], [3, 6], [8], [9]], 392227),
    ([((0, 38), (4, 31), (5, 23), (8, 8)), ((8, 11), (5, 10), (6, 8), (2, 4)), ((9, 13), (6, 10), (1, 9), (2, 4)),
     ((0, 19), (8, 10), (3, 8), (6, 4)), ((9, 18), (8, 10), (1, 8), (7, 6)), ((9, 19), (1, 10), (4, 8), (2, 4))],
     [[0], [5], [2, 1], [6, 3], [8], [9]], 381434),
    ([((0, 38), (8, 23), (6, 19), (3, 15)), ((9, 19), (4, 10), (5, 8), (1, 4)), ((0, 19), (9, 10), (2, 8), (1, 4)),
     ((8, 16), (0, 9), (6, 8), (7, 4)), ((8, 36), (3, 23), (4, 19), (9, 15)), ((9, 36), (2, 23), (6, 19), (1, 15))],
     [[0], [4], [2, 1], [7, 6], [8], [9]], 354633),
    ([((0, 38), (6, 23), (5, 19), (8, 15)), ((9, 19), (4, 10), (2, 8), (5, 4)), ((0, 19), (9, 10), (2, 8), (1, 4)),
     ((8, 19), (9, 10), (6, 8), (7, 4)), ((8, 36), (3, 23), (4, 19), (7, 15)), ((9, 36), (3, 23), (1, 19), (6,
     15))], [[0], [4], [1, 2], [7, 6], [8], [9]], 326883),
    ([((0, 38), (5, 23), (4, 17), (1, 15)), ((0, 19), (5, 10), (3, 8), (6, 4)), ((0, 19), (6, 10), (4, 8), (2, 4)),
     ((0, 19), (3, 10), (1, 8), (2, 4))], [[0], [5], [2, 4], [3]], 375583),
    ([((0, 38), (5, 31), (6, 19), (1, 15)), ((0, 19), (4, 10), (3, 8), (2, 4)), ((8, 21), (7, 10), (2, 8), (1, 4)),
     ((6, 30), (4, 19), (7, 10), (1, 9)), ((8, 36), (3, 23), (4, 21), (1, 15))], [[0], [4], [1, 2], [6, 7], [8]],
     348658),
    ([((0, 38), (5, 23), (2, 17), (4, 12)), ((0, 19), (3, 10), (5, 8), (6, 4)), ((8, 19), (5, 10), (2, 8), (1, 4)),
     ((6, 38), (7, 30), (8, 19), (2, 10)), ((8, 36), (3, 23), (6, 19), (4, 15))], [[0], [3], [1, 2], [6, 7], [8]],
     381923),
    ([((0, 40), (6, 32), (5, 19), (1, 15)), ((9, 16), (4, 10), (1, 8), (3, 4)), ((0, 19), (6, 10), (2, 8), (1, 4)),
     ((8, 19), (4, 10), (6, 8), (7, 4)), ((8, 36), (3, 24), (4, 19), (1, 15)), ((9, 36), (5, 23), (7, 19), (2,
     15))], [[0], [4], [1, 2], [7, 6], [8], [9]], 386837),
    ([((0, 38), (6, 32), (1, 19), (7, 15)), ((9, 19), (4, 10), (2, 8), (1, 4)), ((0, 19), (7, 10), (1, 8), (2, 4)),
     ((8, 20), (1, 10), (6, 8), (7, 4)), ((8, 36), (5, 23), (4, 19), (7, 15)), ((9, 36), (8, 23), (1, 19), (5,
     16))], [[0], [4], [1, 2], [7, 6], [8], [9]], 365806),
    ([((0, 38), (5, 23), (4, 17), (1, 8)), ((8, 11), (5, 10), (3, 8), (6, 4)), ((9, 19), (4, 10), (1, 8), (7, 4)),
     ((0, 19), (1, 10), (6, 8), (3, 4)), ((0, 18), (8, 10), (7, 8), (1, 4)), ((9, 19), (1, 10), (2, 8), (8, 5))],
     [[0], [5], [7, 1], [6, 3], [8], [9]], 329126),
    ([((0, 38), (6, 32), (1, 19), (7, 15)), ((9, 19), (4, 10), (2, 8), (1, 4)), ((0, 19), (7, 10), (1, 8), (2, 4)),
     ((8, 20), (1, 10), (6, 8), (7, 4)), ((8, 36), (5, 34), (4, 19), (7, 15)), ((9, 36), (0, 23), (1, 19), (2,
     16))], [[0], [4], [1, 2], [7, 6], [8], [9]], 369024),
    ([((0, 38), (6, 32), (8, 19), (5, 15)), ((9, 19), (4, 10), (5, 7), (1, 4)), ((0, 19), (7, 10), (2, 7), (1, 4)),
     ((8, 19), (9, 10), (7, 8), (6, 4)), ((8, 36), (4, 29), (3, 19), (2, 15)), ((9, 38), (2, 23), (4, 15), (1,
     10))], [[0], [4], [1, 2], [7, 6], [8], [9]], 383971),
    ([((0, 38), (6, 27), (7, 19), (5, 15)), ((9, 19), (4, 10), (1, 8), (5, 2)), ((0, 19), (7, 10), (1, 8), (2, 4)),
     ((8, 19), (5, 10), (7, 8), (6, 4)), ((8, 36), (4, 23), (1, 18), (3, 16)), ((9, 36), (1, 19), (6, 15), (5, 7))],
     [[0], [4], [2, 1], [7, 6], [8], [9]], 383700),
    ([((0, 38), (6, 23), (7, 15), (5, 9)), ((9, 19), (4, 10), (5, 8), (2, 6)), ((0, 19), (6, 10), (2, 8), (1, 4)),
     ((8, 19), (4, 10), (6, 8), (7, 4)), ((8, 36), (4, 24), (3, 19), (2, 15)), ((9, 36), (4, 23), (2, 19), (8,
     15))], [[0], [4], [1, 2], [7, 6], [8], [9]], 392942),
    ([((0, 40), (4, 20), (1, 17), (2, 7)), ((0, 20), (3, 10), (1, 8), (2, 4))], [[0], [3]], 329618),
    ([((0, 38), (3, 19), (2, 17), (1, 14)), ((0, 19), (5, 10), (1, 8), (2, 4))], [[0], [5]], 336271),
    ([((0, 40), (5, 20), (1, 17), (2, 7)), ((0, 20), (3, 10), (1, 8), (5, 4))], [[0], [3]], 384001),
    ([((0, 38), (5, 23), (1, 17), (4, 16)), ((0, 19), (5, 10), (6, 7), (3, 4)), ((0, 19), (6, 10), (2, 8), (1, 4))],
     [[0], [5], [2, 1]], 350844),
    ([((0, 38), (4, 23), (5, 17), (1, 15)), ((0, 19), (5, 10), (6, 8), (3, 4)), ((0, 19), (3, 9), (1, 8), (2, 4))],
     [[0], [5], [2, 1]], 345955),
    ([((0, 38), (5, 23), (1, 19), (3, 14)), ((0, 19), (5, 9), (3, 8), (6, 4)), ((0, 19), (1, 10), (2, 8), (4, 3))],
     [[0], [5], [2, 4]], 366369),
    ([((0, 372), (7, 218), (3, 145), (2, 123)), ((0, 283), (1, 148), (5, 143), (8, 6)), ((1, 344), (5, 291), (2,
     157), (7, 144)), ((1, 30), (8, 15), (6, 13), (3, 7))], [[0], [8, 5], [1], [6, 3]], 367319),
    ([((0, 372), (3, 218), (7, 145), (2, 123)), ((0, 283), (1, 148), (5, 143), (8, 6)), ((1, 397), (5, 291), (3,
     157), (7, 144)), ((1, 30), (8, 15), (6, 13), (3, 7))], [[0], [8, 5], [1], [6, 3]], 359002),
    ([((0, 372), (7, 148), (8, 145), (2, 84)), ((0, 150), (1, 148), (4, 143), (5, 6)), ((1, 385), (5, 236), (2,
     215), (7, 93)), ((1, 26), (4, 15), (6, 13), (7, 7))], [[0], [4, 5], [1], [6, 7]], 364775),
    ([((0, 38), (6, 23), (5, 19), (2, 15)), ((9, 19), (4, 10), (5, 8), (1, 4)), ((0, 19), (8, 10), (1, 8), (2, 4)),
     ((8, 19), (5, 10), (6, 8), (7, 4)), ((8, 36), (4, 23), (1, 19), (7, 9)), ((9, 36), (4, 24), (3, 18), (1, 15))],
     [[0], [4], [1, 2], [7, 6], [8], [9]], 382535),
    ([((0, 38), (6, 23), (5, 17), (1, 12)), ((0, 19), (5, 10), (1, 8), (2, 4)), ((0, 19), (6, 10), (1, 8), (2, 4))],
     [[0], [5], [2, 1]], 377472),
    ([((0, 38), (6, 23), (5, 17), (1, 12)), ((0, 19), (5, 10), (2, 8), (3, 4)), ((0, 19), (6, 10), (1, 8), (2, 4))],
     [[0], [5], [2, 1]], 235026),
    ([((0, 22), (8, 17), (4, 16), (5, 2)), ((0, 338), (8, 175), (5, 162), (6, 91)), ((1, 375), (3, 173), (5, 165),
     (2, 104)), ((0, 235), (1, 179), (7, 137), (6, 14)), ((7, 137), (8, 128), (1, 18), (0, 15))], [[0], [5, 6], [1],
     [7], [8]], 341602),
    ([((0, 30), (7, 17), (4, 16), (3, 2)), ((0, 316), (7, 225), (5, 150), (6, 134)), ((1, 363), (2, 188), (3, 131),
     (5, 46)), ((1, 137), (7, 128), (5, 110), (0, 7))], [[0], [6, 5], [1], [7]], 355643),
    ([((0, 30), (7, 17), (4, 16), (3, 2)), ((0, 338), (1, 148), (6, 146), (5, 91)), ((1, 342), (3, 173), (5, 152),
     (2, 72)), ((1, 235), (7, 170), (5, 128), (4, 9))], [[0], [5, 6], [1], [7]], 273530),
    ([((0, 38), (5, 23), (1, 17), (4, 15)), ((0, 19), (5, 10), (3, 8), (6, 4)), ((0, 19), (5, 10), (2, 8), (4, 4)),
     ((0, 19), (7, 10), (3, 8), (6, 4))], [[0], [5], [2, 4], [7]], 363043),
    ([((0, 39), (5, 18), (4, 16), (3, 12)), ((0, 19), (5, 10), (3, 8), (4, 3))], [[0], [3, 4]], 389272),
    ([((0, 40), (2, 24), (4, 14), (3, 13)), ((0, 34), (1, 18), (3, 14), (2, 13))], [[0], [2, 3]], 371299),
    ([((0, 38), (1, 19), (2, 17), (3, 14)), ((0, 19), (5, 10), (1, 8), (2, 4))], [[0], [2, 1]], 383367),
    ([((0, 38), (5, 32), (6, 19), (1, 15)), ((9, 20), (4, 10), (6, 8), (1, 4)), ((0, 19), (7, 10), (2, 8), (1, 4)),
     ((8, 19), (2, 10), (5, 8), (7, 4)), ((8, 34), (3, 23), (4, 19), (7, 7)), ((9, 36), (8, 23), (2, 19), (1, 15))],
     [[0], [4], [1, 2], [7, 5], [8], [9]], 381284),
    ([((0, 38), (5, 32), (6, 19), (1, 15)), ((9, 20), (4, 10), (2, 8), (1, 4)), ((0, 19), (6, 10), (2, 8), (1, 4)),
     ((8, 19), (2, 10), (5, 8), (7, 4)), ((8, 34), (3, 23), (4, 19), (7, 7)), ((9, 36), (8, 23), (2, 19), (1, 15))],
     [[0], [4], [1, 2], [7, 5], [8], [9]], 383430),
    ([((0, 38), (6, 23), (2, 19), (7, 15)), ((9, 19), (4, 10), (5, 8), (1, 4)), ((0, 19), (7, 10), (2, 8), (1, 7)),
     ((8, 19), (5, 11), (7, 8), (6, 4)), ((8, 36), (4, 23), (3, 19), (1, 15)), ((9, 36), (1, 22), (6, 15), (4, 7))],
     [[0], [4], [1, 2], [7, 6], [8], [9]], 370848),
    ([((0, 372), (3, 218), (8, 127), (7, 123)), ((0, 212), (6, 148), (4, 143), (5, 6)), ((1, 397), (2, 220), (4,
     192), (3, 38)), ((1, 30), (3, 15), (6, 13), (7, 7))], [[0], [5, 4], [1], [6, 7]], 392635),
    ([((0, 372), (3, 153), (7, 148), (8, 128)), ((0, 150), (1, 148), (4, 143), (5, 6)), ((1, 397), (4, 299), (2,
     215), (8, 128)), ((1, 30), (5, 17), (6, 13), (7, 7))], [[0], [4, 5], [1], [6, 7]], 357892),
    ([((0, 372), (7, 179), (8, 145), (2, 84)), ((0, 162), (1, 148), (4, 143), (5, 6)), ((1, 385), (2, 236), (5,
     215), (7, 93)), ((1, 26), (4, 15), (6, 11), (7, 7))], [[0], [4, 5], [1], [6, 7]], 389844),
    ([((0, 22), (3, 11), (2, 7), (4, 5)), ((0, 28), (8, 15), (11, 13), (7, 3)), ((1, 27), (10, 15), (6, 13), (0,
     8)), ((1, 14), (8, 12), (7, 6), (9, 5)), ((2, 38), (4, 34), (13, 21), (11, 13)), ((2, 353), (12, 226), (6,
     200), (8, 4)), ((12, 15), (7, 13), (3, 3), (0, 1)), ((1, 30), (13, 14), (8, 12), (9, 9))], [[0], [11, 7], [1],
     [9, 8], [2], [6], [12], [13]], 1),
    ([((0, 22), (7, 11), (6, 7), (3, 5)), ((0, 28), (8, 15), (7, 12), (10, 3)), ((1, 27), (4, 15), (6, 13), (0, 8)),
     ((8, 12), (9, 11), (1, 6), (0, 5)), ((2, 38), (13, 21), (4, 18), (5, 17)), ((2, 353), (12, 226), (6, 187), (8,
     1)), ((12, 15), (0, 14), (11, 13), (10, 3)), ((1, 30), (13, 14), (8, 12), (2, 9))], [[0], [10, 7], [1], [9, 8],
     [2], [6], [12], [13]], 1),
    ([((0, 22), (12, 11), (2, 7), (3, 5)), ((0, 28), (8, 15), (7, 12), (10, 3)), ((1, 27), (5, 15), (6, 13), (0,
     8)), ((9, 12), (0, 11), (1, 6), (8, 5)), ((2, 38), (13, 21), (4, 18), (5, 17)), ((2, 353), (12, 226), (6, 187),
     (13, 1)), ((0, 19), (12, 15), (7, 13), (3, 3)), ((1, 30), (13, 14), (8, 12), (9, 9))], [[0], [10, 7], [1], [9,
     8], [2], [6], [12], [13]], 0),
    ([((0, 367), (7, 252), (2, 237), (8, 21)), ((4, 88), (9, 74), (6, 72), (0, 13)), ((1, 279), (9, 206), (5, 153),
     (4, 125)), ((4, 276), (1, 241), (2, 211), (6, 37)), ((0, 395), (8, 206), (5, 153), (2, 110)), ((1, 395), (9,
     206), (3, 157), (8, 153))], [[0], [4], [1], [6, 2], [8], [9]], 6),
    ([((0, 367), (7, 252), (2, 237), (5, 35)), ((4, 88), (9, 74), (6, 72), (7, 4)), ((1, 279), (9, 242), (2, 153),
     (5, 125)), ((4, 342), (8, 241), (2, 211), (6, 37)), ((0, 395), (8, 206), (5, 153), (1, 110)), ((1, 395), (9,
     206), (3, 175), (8, 40))], [[0], [4], [1], [6, 2], [8], [9]], 22),
    ([((0, 367), (7, 252), (2, 237), (8, 35)), ((4, 88), (1, 74), (9, 72), (0, 4)), ((1, 279), (9, 206), (5, 153),
     (0, 125)), ((4, 276), (1, 241), (6, 211), (2, 37)), ((0, 395), (8, 206), (4, 153), (2, 110)), ((1, 395), (9,
     206), (8, 157), (3, 62))], [[0], [4], [1], [6, 2], [8], [9]], 6),
]
CORPUS = [([dict(vi) for vi in v], b, seed) for v, b, seed in CORPUS_RAW]


if __name__ == '__main__':
    sys.exit(main())
