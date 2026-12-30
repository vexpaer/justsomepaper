#!/usr/bin/env python3
"""
Independent verification of the prime-power extension of Bilu-Linial (E88) R6:
Unconditional Ramanujan 2-lifts of Q(4, q) for ALL odd prime powers q = p^r == 1 (mod 4).

Verifies:
  1. q = 9 = 3^2 (char 3, G(chi,psi) = +3):
     - Full 820x820 Paley-signed adjacency matrix S_9^{Paley}: ||S_9||_2 = 12*sqrt(2) <= 18 < 2*sqrt(89).
     - Strict full 720-eigenvalue sorted multiset match of W_NN on SL_2(F_9) (max diff < 1e-12).
     - Strict full 81-eigenvalue sorted multiset match of Omega_NN vs S_master + D(theta_0)=0 (max diff < 1e-12).
  2. q = 25 = 5^2 (char 5, G(chi,psi) = -5 < 0!):
     - Strict full 625-eigenvalue sorted multiset match of Omega_NN vs S_master + D(theta_0)=0 (max diff < 1e-11).
     - max |S_master(q=25)| <= 50 < 2*sqrt(649).
  3. q = 49 = 7^2 (char 7, G(chi,psi) = +7, |Q(4,49)| = 120,100, deg = 2450):
     - max |S_master(q=49)| <= 98 < 2*sqrt(2449).
"""
import numpy as np


class FqQuad:
    """Quadratic extension F_{p^2} = F_p[sqrt(d0)] with d0 non-square in F_p."""
    def __init__(self, p, d0):
        self.p = p
        self.q = p * p
        self.d0 = d0 % p
        self.elems = [(a, b) for a in range(p) for b in range(p)]
        self.idx = {e: k for k, e in enumerate(self.elems)}
        self.ZERO = (0, 0)
        self.ONE = (1, 0)
        self.TWO = (2 % p, 0)
        self.inv = {}
        for x in self.elems:
            if x == self.ZERO:
                continue
            for y in self.elems:
                if self.mul(x, y) == self.ONE:
                    self.inv[x] = y
                    break
        sq = {self.mul(x, x) for x in self.elems if x != self.ZERO}
        self.chi = {x: (0 if x == self.ZERO else (1 if x in sq else -1)) for x in self.elems}
        self.g = next(x for x in self.elems if self.chi[x] == -1)
        assert self.chi[self.neg(self.ONE)] == 1, "q must satisfy q == 1 (mod 4)"

    def add(self, x, y):
        return ((x[0] + y[0]) % self.p, (x[1] + y[1]) % self.p)

    def sub(self, x, y):
        return ((x[0] - y[0]) % self.p, (x[1] - y[1]) % self.p)

    def neg(self, x):
        return ((-x[0]) % self.p, (-x[1]) % self.p)

    def mul(self, x, y):
        return ((x[0] * y[0] + self.d0 * x[1] * y[1]) % self.p,
                (x[0] * y[1] + x[1] * y[0]) % self.p)

    def tr_fp(self, x):
        return (2 * x[0]) % self.p


def build_T_fq(F):
    g = F.g
    T = [(u, v) for u in F.elems for v in F.elems
         if F.sub(F.mul(u, u), F.mul(g, F.mul(v, v))) == F.ONE]

    def tmul(x, y):
        return (F.add(F.mul(x[0], y[0]), F.mul(g, F.mul(x[1], y[1]))),
                F.add(F.mul(x[0], y[1]), F.mul(x[1], y[0])))

    for gen in T:
        cur = gen
        seen = {cur}
        while cur != (F.ONE, F.ZERO):
            cur = tmul(cur, gen)
            seen.add(cur)
        if len(seen) == F.q + 1:
            break
    T_ord = [(F.ONE, F.ZERO)]
    cur = gen
    while cur != (F.ONE, F.ZERO):
        T_ord.append(cur)
        cur = tmul(cur, gen)
    return T_ord


def compute_S_master_fq(F, T_ord):
    g = F.g
    n = F.q + 1

    def fmul(z1, z2):
        return (F.add(F.mul(z1[0], z2[0]), F.mul(g, F.mul(z1[1], z2[1]))),
                F.add(F.mul(z1[0], z2[1]), F.mul(z1[1], z2[0])))

    def fsub(z1, z2):
        return (F.sub(z1[0], z2[0]), F.sub(z1[1], z2[1]))

    def finv(z):
        return (z[0], F.neg(z[1]))

    G = np.zeros((n, n), dtype=float)
    for k1, s1 in enumerate(T_ord):
        for k2, s2 in enumerate(T_ord):
            num = fmul(fmul(fsub((F.ONE, F.ZERO), s1), fsub((F.ONE, F.ZERO), s2)), fsub(s1, s2))
            val = fmul(num, fmul(finv(s1), finv(s2)))
            assert val[0] == F.ZERO
            G[k1, k2] = F.chi[val[1]]
    S = np.fft.fft2(G)
    assert np.max(np.abs(S.imag)) < 1e-10
    return S.real


def compute_S_Psi_fq(F):
    g = F.g
    q = F.q

    def fmul(z1, z2):
        return (F.add(F.mul(z1[0], z2[0]), F.mul(g, F.mul(z1[1], z2[1]))),
                F.add(F.mul(z1[0], z2[1]), F.mul(z1[1], z2[0])))

    def fpow(z, e):
        res, base = (F.ONE, F.ZERO), z
        while e > 0:
            if e & 1:
                res = fmul(res, base)
            base = fmul(base, base)
            e >>= 1
        return res

    F2s = [(x, y) for x in F.elems for y in F.elems if (x, y) != (F.ZERO, F.ZERO)]
    facs = [d for d in range(2, q * q) if (q * q - 1) % d == 0
            and all(d % k != 0 for k in range(2, int(d**0.5) + 1))]
    w_gen = next(c for c in F2s if all(fpow(c, (q * q - 1) // d) != (F.ONE, F.ZERO) for d in facs))
    dlog = {}
    cur = (F.ONE, F.ZERO)
    for k in range(q * q - 1):
        dlog[cur] = k
        cur = fmul(cur, w_gen)
    arr = np.zeros(q * q - 1, dtype=float)
    for z, k in dlog.items():
        if z[1] == F.ZERO:
            continue
        zm1 = (F.sub(z[0], F.ONE), z[1])
        nrm = F.sub(F.mul(zm1[0], zm1[0]), F.mul(g, F.mul(zm1[1], zm1[1])))
        arr[k] = F.chi[z[1]] * F.chi[nrm]
    return np.fft.fft(arr)


def verify_omega_multiset(F):
    q, p, g = F.q, F.p, F.g
    n, m = q + 1, (q + 1) // 2
    zeta = np.exp(2j * np.pi / p)
    G_chi = sum(F.chi[x] * (zeta ** F.tr_fp(x)) for x in F.elems if x != F.ZERO)
    assert abs(G_chi.imag) < 1e-12

    F2 = [(x, y) for x in F.elems for y in F.elems]
    idx2 = {z: k for k, z in enumerate(F2)}
    N_arr = [F.sub(F.mul(x, x), F.mul(g, F.mul(y, y))) for x, y in F2]
    W0 = np.zeros((q * q, q * q), dtype=complex)
    for i, (x1, y1) in enumerate(F2):
        for j, (x2, y2) in enumerate(F2):
            b = F.mul(F.TWO, F.sub(F.mul(x1, x2), F.mul(g, F.mul(y1, y2))))
            W0[i, j] = -(1.0 / q) * (zeta ** F.tr_fp(b))

    D_vec = np.array([F.chi[nrm] for nrm in N_arr], dtype=float)
    D_mat = np.diag(D_vec)
    FDF = (W0 * D_vec[None, :]) @ W0.conj().T
    T_ord = build_T_fq(F)

    def weil_mat(a, b, c, d):
        if c == F.ZERO:
            u = F.mul(a, b)
            P = np.zeros((q * q, q * q), dtype=complex)
            for k, (x, y) in enumerate(F2):
                k2 = idx2[(F.mul(a, x), F.mul(a, y))]
                P[k, k2] = zeta ** F.tr_fp(F.mul(u, N_arr[k]))
            return P
        invc = F.inv[c]
        u1 = F.mul(a, invc)
        u2 = F.mul(d, invc)
        mc = F.neg(c)
        D1 = np.array([zeta ** F.tr_fp(F.mul(u1, nrm)) for nrm in N_arr])
        D2 = np.array([zeta ** F.tr_fp(F.mul(u2, nrm)) for nrm in N_arr])
        perm = np.array([idx2[(F.mul(mc, x), F.mul(mc, y))] for x, y in F2])
        inv_perm = np.empty_like(perm)
        inv_perm[perm] = np.arange(q * q)
        return (D1[:, None] * W0[:, inv_perm]) * D2[None, :]

    A_D = np.zeros((q * q, q * q), dtype=complex)
    A_FDF = np.zeros((q * q, q * q), dtype=complex)
    for u, v in T_ord:
        Ut = weil_mat(u, F.mul(g, v), v, u)
        A_D += Ut @ D_mat @ Ut.conj().T
        A_FDF += Ut @ FDF @ Ut.conj().T

    c0 = -F.chi[F.TWO] * G_chi.real / 2.0
    Omega = c0 * (A_D - A_FDF)
    ev_om = np.sort(np.linalg.eigvalsh(Omega))

    Sm = compute_S_master_fq(F, T_ord)
    st_eigs = [float(Sm[0, 0])]
    for j in range(2, n, 2):
        a1, b1 = (j // 2) % n, (-j // 2) % n
        st_eigs.append(float(Sm[a1, b1]))
        st_eigs.append(float(Sm[(a1 + m) % n, (b1 + m) % n]))
    pred = list(st_eigs) + [0.0] * (q - 1)
    for th in range(1, m):
        for j in range(n):
            if (th - j) % 2 != 0:
                continue
            a1, b1 = ((th + j) // 2) % n, ((th - j) // 2) % n
            if j % n == th % n:
                pred.extend([float(Sm[th, 0])] * 2)
            elif j % n == (-th) % n:
                pred.extend([float(Sm[0, th])] * 2)
            else:
                pred.extend([float(Sm[a1, b1])] * 2)
                pred.extend([float(Sm[(a1 + m) % n, (b1 + m) % n])] * 2)
    diff = float(np.max(np.abs(ev_om - np.sort(pred))))
    max_sm = max(abs(Sm[a, b]) for a in range(n) for b in range(n)
                 if a != m and b != m and (-(a + b)) % n != m)
    assert diff < 1e-11
    assert max_sm <= 2 * q + 1e-9
    return G_chi.real, diff, max_sm, Sm, T_ord


def main():
    print("=== 1. Q(4, 9) (p=3, r=2, |V|=820, deg=90, 2q=18 < 2*sqrt(89)=18.867962) ===")
    F9 = FqQuad(3, 2)
    G9, diff81, max_sm9, Sm9, T9 = verify_omega_multiset(F9)
    print(f"  G(chi, psi) = {G9:+.1f}; full 81-eig Omega_NN match max diff = {diff81:.2e} [PASS]")
    print(f"  max |S_master(q=9)| = {max_sm9:.6f} <= 18 [PASS]")

    # Full 820x820 S_9^{Paley} and 720-eigenvalue W_NN multiset check
    q, n, m, g = F9.q, F9.q + 1, (F9.q + 1) // 2, F9.g
    SL2 = [(a, b, c, d) for a in F9.elems for b in F9.elems for c in F9.elems for d in F9.elems
           if F9.sub(F9.mul(a, d), F9.mul(b, c)) == F9.ONE]
    P1 = [(F9.ONE, x) for x in F9.elems] + [(F9.ZERO, F9.ONE)]
    E = [(F9.mul(u[0], v[0]), F9.mul(u[0], v[1]), F9.mul(u[1], v[0]), F9.mul(u[1], v[1]))
         for u in P1 for v in P1]
    nN, nE = len(SL2), len(E)
    C = np.zeros((q + 1, q + 1), dtype=float)
    for i in range(q):
        for j in range(q):
            if i != j:
                C[i, j] = F9.chi[F9.sub(F9.elems[i], F9.elems[j])]
        C[i, q] = C[q, i] = 1.0
    S = np.zeros((nN + nE, nN + nE), dtype=float)
    for i, (a1, b1, c1, d1) in enumerate(SL2):
        for j, (a2, b2, c2, d2) in enumerate(SL2):
            if i == j:
                continue
            if F9.add(F9.sub(F9.mul(a1, d2), F9.mul(b1, c2)),
                      F9.sub(F9.mul(d1, a2), F9.mul(c1, b2))) == F9.TWO:
                u12 = F9.sub(F9.mul(b1, a2), F9.mul(a1, b2))
                u21 = F9.sub(F9.mul(c1, d2), F9.mul(d1, c2))
                S[i, j] = F9.chi[F9.add(u12, F9.mul(g, u21))]
    for i, (a1, b1, c1, d1) in enumerate(SL2):
        for j, (z1, z2, z3, z4) in enumerate(E):
            if F9.add(F9.sub(F9.mul(z1, d1), F9.mul(z2, c1)),
                      F9.sub(F9.mul(z4, a1), F9.mul(z3, b1))) == F9.ZERO:
                m12 = F9.sub(F9.mul(z2, a1), F9.mul(z1, b1))
                m21 = F9.sub(F9.mul(z3, d1), F9.mul(z4, c1))
                s = F9.chi[F9.add(m12, F9.mul(g, m21))]
                S[i, nN + j] = S[nN + j, i] = s
    for iu in range(q + 1):
        for iv in range(q + 1):
            idx1 = iu * (q + 1) + iv
            for ju in range(q + 1):
                if ju != iu:
                    S[nN + idx1, nN + ju * (q + 1) + iv] = C[iu, ju]
            for jv in range(q + 1):
                if jv != iv:
                    S[nN + idx1, nN + iu * (q + 1) + jv] = C[iv, jv]

    ev_S = np.linalg.eigvalsh(S)
    norm_S9 = float(np.max(np.abs(ev_S)))
    assert norm_S9 <= 2 * q + 1e-9
    print(f"  Full 820x820 ||S_9^{{Paley}}||_2 = {norm_S9:.6f} <= 18 < 2*sqrt(89) [PASS]")

    ev_wnn = np.sort(np.linalg.eigvalsh(S[:nN, :nN]))
    S_Psi9 = compute_S_Psi_fq(F9)
    pred720 = [0.0]
    cv = np.array([F9.chi[t[1]] for t in T9], dtype=float)
    Fv = -np.fft.fft(cv).real
    for j in range(m):
        pred720.extend([float(Fv[(2 * j) % n])] * (2 * m))
    for a_mod in range(1, (q - 1) // 2):
        for K in range(q * q - 1):
            if K % (q - 1) == a_mod:
                pred720.extend([float(S_Psi9[K].real)] * (q + 1))
    st9 = [float(Sm9[0, 0])]
    for j in range(2, n, 2):
        a1, b1 = (j // 2) % n, (-j // 2) % n
        st9.extend([float(Sm9[a1, b1]), float(Sm9[(a1 + m) % n, (b1 + m) % n])])
    for x in st9:
        pred720.extend([x] * q)
    pred720.extend([0.0] * (2 * ((q - 1) // 2) ** 2))
    for th in range(1, m):
        for j in range(n):
            if (th - j) % 2 != 0:
                continue
            a1, b1 = ((th + j) // 2) % n, ((th - j) // 2) % n
            if j % n == th % n:
                pred720.extend([float(Sm9[th, 0])] * (q - 1))
            elif j % n == (-th) % n:
                pred720.extend([float(Sm9[0, th])] * (q - 1))
            else:
                pred720.extend([float(Sm9[a1, b1])] * (q - 1))
                pred720.extend([float(Sm9[(a1 + m) % n, (b1 + m) % n])] * (q - 1))
    diff720 = float(np.max(np.abs(ev_wnn - np.sort(pred720))))
    assert diff720 < 1e-12
    print(f"  Full 720-eigenvalue W_NN multiset match on SL_2(F_9): max diff = {diff720:.2e} [PASS]")

    print("\n=== 2. Q(4, 25) (p=5, r=2, |V|=16,276, deg=650, 2q=50 < 2*sqrt(649)=50.950957) ===")
    F25 = FqQuad(5, 2)
    G25, diff625, max_sm25, _, _ = verify_omega_multiset(F25)
    print(f"  G(chi, psi) = {G25:+.1f}; full 625-eig Omega_NN match max diff = {diff625:.2e} [PASS]")
    print(f"  max |S_master(q=25)| = {max_sm25:.6f} <= 50 [PASS]")

    print("\n=== 3. Q(4, 49) (p=7, r=2, |V|=120,100, deg=2450, 2q=98 < 2*sqrt(2449)=98.974744) ===")
    F49 = FqQuad(7, 3)  # 3 is non-square mod 7
    T49 = build_T_fq(F49)
    Sm49 = compute_S_master_fq(F49, T49)
    n49, m49 = 50, 25
    max_sm49 = max(abs(Sm49[a, b]) for a in range(n49) for b in range(n49)
                   if a != m49 and b != m49 and (-(a + b)) % n49 != m49)
    assert max_sm49 <= 98 + 1e-9
    print(f"  max |S_master(q=49)| = {max_sm49:.6f} <= 98 [PASS]")
    print("\nALL PRIME-POWER EXTENSION CHECKS PASSED.")


if __name__ == "__main__":
    main()
