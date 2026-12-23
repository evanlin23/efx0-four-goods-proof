#!/usr/bin/env python3
"""Two exact examples about the key (Phi, Sigma), with the definitions of Lean4k/Core.lean and Lean4k/Defs.lean written again in Python.
1. The step One.top of the RELEASED proof can lower Sigma: a run along a cycle y -> w -> z -> y, from a regular state without a valid split.
2. An improvement in the sense of the text (a larger key) can lower Sigma.
All commit systems are empty here. This is a check of two examples, not a proof about all states. Run: python3 examples/sigma_falls.py"""
from itertools import combinations, product

def subs(S):
    S = sorted(S)
    return [frozenset(c) for k in range(len(S) + 1) for c in combinations(S, k)]

class Core:
    def __init__(s, goods, vals):          # goods[i] = (a,b,c,d), vals[i] = their values
        s.n = range(len(goods)); s.g = goods; s.x = vals
        s.G = frozenset(g for t in goods for g in t)
        for i in s.n:
            a, b, c, d = vals[i]
            assert a > b > c > d > 0 and a < b + c + d
            assert len({s.val(i, S) for S in subs(goods[i])}) == 16      # distinct subset sums
    def v(s, i, g): return dict(zip(s.g[i], s.x[i])).get(g, 0)
    def val(s, i, S): return sum(s.v(i, g) for g in S)
    def R(s, i): return frozenset(s.g[i])
    def K(s, i): return frozenset(s.g[i][2:])
    def T3(s, i): return frozenset(s.g[i][1:])
    def mild(s, i): a, b, c, d = s.x[i]; return b < c + d < a
    def locked(s, i): a, b, c, d = s.x[i]; return a < b + d and a + d < b + c
    def safe(s, i, B): return s.val(i, s.R(i) - B) <= s.val(i, B)
    def ad(s, i): return frozenset((s.g[i][0], s.g[i][3]))
    def adm(s, i, B):
        return B <= s.R(i) and (len(B) <= 1 or s.safe(i, B) or (B <= s.T3(i) and len(B) == 2 and s.x[i][0] < s.val(i, B))
            or (s.mild(i) and B == s.K(i)) or (s.locked(i) and B == s.ad(i)))
    def edges(s, i, B):
        up = [T for T in subs(s.R(i) - B) if s.val(i, T) > s.val(i, B)]
        return [T for T in up if not any(U < T for U in up)]
    def phi0(s, i, B):
        a, b, c, d = s.x[i]
        p = b + d if s.locked(i) and B == s.ad(i) else s.val(i, B)
        if not s.mild(i): return p
        if B in (frozenset([s.g[i][1]]), s.K(i)): return 0
        return p - a if p < a else p - a + 1
    def phi(s, i, B):                      # the scale with consecutive integers
        lv = {s.phi0(i, C) for C in subs(s.R(i)) if s.adm(i, C)}
        return sum(x < s.phi0(i, B) for x in lv) - (sum(x < 0 for x in lv) if s.mild(i) else 0)
    # states
    def J(s, P): return s.G - frozenset().union(*P)
    def needed(s, P): return {g for i in s.n for T in s.edges(i, P[i]) if len(T) == 1 for g in T}
    def low(s, P, i): return s.mild(i) and s.val(i, P[i]) < s.x[i][0]
    def frozen(s, P, i): return len(P[i]) == 1 and P[i] <= s.needed(P)
    def regular(s, P):
        N = s.needed(P)
        return (all(s.adm(i, P[i]) for i in s.n) and all(not P[i] & P[j] for i in s.n for j in s.n if i < j)
            and not s.J(P) & N and all(len(B) < 2 or not B & N for B in P)
            and not any(T < P[i] for i in s.n for j in s.n if i != j for T in s.edges(j, P[j]))
            and all(any(s.mild(z) and P[z] == {s.g[z][0]} and s.g[z][0] == s.g[i][0] for z in s.n) for i in s.n if s.low(P, i)))
    def split(s, P):
        J = sorted(s.J(P)); F = [i for i in s.n if not s.frozen(P, i)]
        for own in product(F, repeat=len(J)):
            X = [P[i] | {g for g, o in zip(J, own) if o == i} for i in s.n]
            if not any(T < X[i] for i in s.n for j in s.n if i != j for T in s.edges(j, P[j])): return X
    def Phi(s, P): return sum(s.mild(i) and not s.low(P, i) for i in s.n)
    def phis(s, P): return [s.phi(i, P[i]) for i in s.n]
    def own_improvement(s, P):             # a free agent moves alone to a better base in P_x + J, and the state stays regular
        for x in s.n:
            if not s.frozen(P, x):
                for T in subs((P[x] | s.J(P)) & s.R(x)):
                    if s.adm(x, T) and s.phi(x, T) > s.phi(x, P[x]) and s.regular([T if i == x else P[i] for i in s.n]): return x, T

f = lambda *g: frozenset(g)
def show(I, P, Q):
    print("  Phi %d -> %d,  phi %s -> %s,  Sigma %d -> %d" % (I.Phi(P), I.Phi(Q), I.phis(P), I.phis(Q), sum(I.phis(P)), sum(I.phis(Q))))

print("1. One.top of the release: z = 0, w = 1, y = 2")
I = Core([(0, 1, 2, 5), (3, 1, 2, 4), (0, 3, 4, 6)], [(20, 12, 11, 4), (20, 18, 16, 15), (20, 10, 9, 4)])
P = [f(0), f(1, 2), f(3)]
z, w, y = 0, 1, 2
J = I.J(P)
assert I.regular(P) and I.split(P) is None and I.own_improvement(P) is None
# w is a live pair holder, not locked, whose base is a hard edge of z, and z is not a pair holder: w is in H, and s(w) = z
assert not I.locked(w) and not I.safe(w, P[w]) and P[w] <= I.T3(w) and I.val(w, P[w]) > I.x[w][0] and P[w] in I.edges(z, P[z])
# z = z_t is mild and frozen at its top; y is soft with the same top, so U_t is not empty, and s(z) = y
assert I.mild(z) and P[z] == {I.g[z][0]} and I.mild(y) and P[y] == {I.g[y][1]} and not I.frozen(P, y) and I.g[y][0] == I.g[z][0]
# the only pair holder is w, and it is in H, so y has no children and e(y) = y
# y has an option (a claim on y) with exit w: T = {a_w, d_w} inside P_y + J, no edge of another agent strictly inside T, cost {d_w}
T = f(3, 4)
assert T in I.edges(w, P[w]) and T <= P[y] | J and T & J == {4} and I.g[w][0] in P[y]
assert not any(U < T for i in I.n if i != y for U in I.edges(i, P[i]))
# One.top: y hands {a_w} to w; One.base: w hands its base to z, and z hands {t} to y
Q = [P[w], f(I.g[w][0]), P[z]]
assert I.regular(Q)
print("  the exchange of the release"); show(I, P, Q)
assert I.Phi(Q) > I.Phi(P) and sum(I.phis(Q)) < sum(I.phis(P))
# the rerouted exchange of this folder: w keeps one good and gets {a_w, k}, z falls to {b_z}, y gets {t}
Q = [f(1), f(3, 2), f(0)]
assert I.regular(Q)
print("  the exchange of this folder"); show(I, P, Q)
assert I.Phi(Q) >= I.Phi(P) and sum(I.phis(Q)) > sum(I.phis(P))

print("2. a larger key with a smaller Sigma")
I = Core([(0, 1, 2, 3), (0, 4, 5, 6), (7, 8, 9, 10)], [(20, 12, 11, 4), (20, 12, 11, 4), (20, 18, 16, 15)])
P, Q = [f(1), f(0), f(7, 8)], [f(0), f(4, 5), f(9, 10)]
assert I.regular(P) and I.regular(Q)
show(I, P, Q)
assert I.Phi(Q) > I.Phi(P) and sum(I.phis(Q)) < sum(I.phis(P))
print("OK")
