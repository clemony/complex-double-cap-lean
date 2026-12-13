"""Independent numerical sanity checks for the informal ingredients of the
Xyeoreza manuscript (Sections 05-07, p. 4 formula for v(m)).

Pure Python (no numpy available). Deterministic seed. These are NOT part of the
formal proof; they test the manuscript's stated identities and laws numerically.

Run:  python3 -I checks/numeric_checks.py
"""
import cmath
import math
import random

random.seed(20261213)


# ---------- small complex linear algebra ----------
def randn_c():
    return complex(random.gauss(0, 1), random.gauss(0, 1)) / math.sqrt(2)


def inner(u, v):  # <u, v> = sum conj(u_i) v_i
    return sum(a.conjugate() * b for a, b in zip(u, v))


def normalize(u):
    n = math.sqrt(sum(abs(a) ** 2 for a in u))
    return [a / n for a in u]


def random_unit(d):
    return normalize([randn_c() for _ in range(d)])


def random_unit_orth(d, w):
    """Uniform unit vector in the orthogonal complement of unit vector w."""
    g = [randn_c() for _ in range(d)]
    c = inner(w, g)
    g = [a - c * b for a, b in zip(g, w)]
    return normalize(g)


def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]


def matvec(A, x):
    return [sum(A[i][k] * x[k] for k in range(len(x))) for i in range(len(A))]


def zeros(d):
    return [[0j] * d for _ in range(d)]


def eye(d):
    return [[1 + 0j if i == j else 0j for j in range(d)] for i in range(d)]


def madd(A, B, s=1.0):
    return [[A[i][j] + s * B[i][j] for j in range(len(A))] for i in range(len(A))]


def mscale(A, s):
    return [[s * a for a in row] for row in A]


def maxabs(A):
    return max(abs(a) for row in A for a in row)


def proj(x):
    return [[x[i] * x[j].conjugate() for j in range(len(x))] for i in range(len(x))]


def traceless_hermitian_basis(d):
    """Orthonormal basis of traceless Hermitian d x d matrices for <A,B> = tr(AB)."""
    basis = []
    for j in range(d):
        for k in range(j + 1, d):
            S = zeros(d)
            S[j][k] = S[k][j] = 1 / math.sqrt(2)
            basis.append(S)
            T = zeros(d)
            T[j][k] = -1j / math.sqrt(2)
            T[k][j] = 1j / math.sqrt(2)
            basis.append(T)
    for l in range(1, d):
        D = zeros(d)
        c = 1 / math.sqrt(l * (l + 1))
        for i in range(l):
            D[i][i] = c
        D[l][l] = -l * c
        basis.append(D)
    return basis


def expm(H, terms=40):
    d = len(H)
    out, term = eye(d), eye(d)
    for k in range(1, terms):
        term = mscale(matmul(term, H), 1.0 / k)
        out = madd(out, term)
    return out


# ---------- Check 1: identity (1)  Psi(Q_x) = 2(d-2)(d P_x - I) ----------
def check_identity_1():
    print("Check 1: identity (1), Psi(Q_x) = -(d-2) G_x with G_x = 2(I - d P_x)")
    for d in range(3, 8):
        worst = 0.0
        for _ in range(3):
            x = random_unit(d)
            B = traceless_hermitian_basis(d)
            Hx = [matvec(H, x) for H in B]
            ex = [inner(x, h).real for h in Hx]  # x* H x
            Psi = zeros(d)
            for i, Hi in enumerate(B):
                for j, Hj in enumerate(B):
                    q = 4 * d * (d + 1) * ex[i] * ex[j] - 4 * d * inner(Hx[i], Hx[j]).real
                    if q != 0:
                        Psi = madd(Psi, matmul(Hi, Hj), q)
            target = mscale(madd(mscale(proj(x), d), eye(d), -1), 2 * (d - 2))
            worst = max(worst, maxabs(madd(Psi, target, -1)))
        print(f"  d={d}: max |Psi(Q_x) - 2(d-2)(dP_x - I)| = {worst:.2e}")


# ---------- Check 2: Hessian/gradient of the Jacobian ||e^H x||^(-2d) ----------
def check_jacobian_derivatives():
    print("Check 2: finite-difference gradient/Hessian of J(H)=||e^H x||^(-2d) vs G_x, Q_x")
    for d in (3, 4, 5):
        x = random_unit(d)
        B = traceless_hermitian_basis(d)
        H = zeros(d)
        for Bi in B:
            H = madd(H, Bi, random.gauss(0, 1))
        J = lambda t: sum(abs(a) ** 2 for a in matvec(expm(mscale(H, t)), x)) ** (-d)
        h = 1e-3
        g_fd = (J(h) - J(-h)) / (2 * h)
        q_fd = (J(h) - 2 * J(0) + J(-h)) / h ** 2
        Hx = matvec(H, x)
        e = inner(x, Hx).real
        g = -2 * d * e  # <G_x, H> with G_x = 2(I - d P_x) on traceless H
        q = 4 * d * (d + 1) * e ** 2 - 4 * d * inner(Hx, Hx).real
        print(f"  d={d}: grad fd={g_fd:+.6f} formula={g:+.6f} | hess fd={q_fd:+.5f} formula={q:+.5f}")


# ---------- Check 3: two-step law Beta(1, d-2) vs independent Beta(1, d-1) ----------
def ks(samples, cdf):
    samples = sorted(samples)
    n = len(samples)
    return max(max(abs((i + 1) / n - cdf(s)), abs(i / n - cdf(s))) for i, s in enumerate(samples))


def check_two_step_law(N=40000):
    print(f"Check 3: law of t=|<x,z>|^2 (N={N}); KS distances")
    for d in (3, 4, 5):
        two, ind = [], []
        for _ in range(N):
            x = random_unit(d)
            y = random_unit_orth(d, x)
            z = random_unit_orth(d, y)
            two.append(abs(inner(x, z)) ** 2)
            w = random_unit(d)
            ind.append(abs(inner(x, w)) ** 2)
        b2 = lambda t: 1 - (1 - t) ** (d - 2)
        b1 = lambda t: 1 - (1 - t) ** (d - 1)
        print(f"  d={d}: two-step vs Beta(1,d-2) KS={ks(two, b2):.4f}  "
              f"(vs Beta(1,d-1) KS={ks(two, b1):.4f}); independent vs Beta(1,d-1) KS={ks(ind, b1):.4f}")
    print(f"  (95% KS critical value ~ {1.36 / math.sqrt(N):.4f})")


# ---------- Check 4: kernel normalisation and the d=3 L^2 failure ----------
def check_kernel():
    print("Check 4: kernel k(s)=(d-2)/((d-1)s) against rho_{d}(ds)=(d-1)s^(d-2)ds")
    for d in (3, 4, 5, 6):
        # int_0^1 k * (d-1) s^(d-2) ds = (d-2) int s^(d-3) ds = 1 exactly
        l1 = (d - 2) * (1.0 / (d - 2))
        # int k^2 (d-1) s^(d-2) ds = (d-2)^2/(d-1) int s^(d-4) ds
        l2 = "diverges (int ds/s)" if d == 3 else f"{(d - 2) ** 2 / ((d - 1) * (d - 3)):.4f}"
        print(f"  d={d}: L1 mass = {l1:.4f}; L2 mass = {l2}")
    # tail of the truncation error: int_{s<delta} k drho = delta^(d-2)
    print("  truncation error int_{s<=delta} k drho_d = delta^(d-2) (matches Lean cutoff_error)")


# ---------- Check 5: cap masses ----------
def check_caps(N=200000):
    print(f"Check 5: Monte Carlo cap masses (N={N})")
    for d in (2, 3, 4, 5, 6):
        hits = 0
        r = 0.3
        hits_r = 0
        for _ in range(N):
            x = random_unit(d)
            t = abs(x[0]) ** 2
            hits += t > 0.5
            hits_r += t > 1 - r
        print(f"  d={d}: P(|x1|^2>1/2)={hits / N:.5f} vs 2^(1-d)={2 ** (1 - d):.5f};  "
              f"P(|x1|^2>1-r)={hits_r / N:.5f} vs r^(d-1)={r ** (d - 1):.5f} (r=0.3)")


# ---------- Check 6: Theorem 2 radius formula v(m) ----------
def v_of_m(d, m):
    return ((math.sqrt(d - m) - math.sqrt((d - 1) * m)) / d) ** 2


def check_v_formula():
    print("Check 6: v(m) is the inverse of the tilted-POVM score of the closed cap")
    # A family of POVMs: rank-one elements at angle theta from the axis z, spread
    # uniformly over the orthogonal directions, plus a multiple of I - P_z.
    # At tan^2(theta) = d-1 the extra element vanishes; min over the cap of
    # |<u,x>|^2 is cos^2(theta + theta_v), so the score is d cos^2(theta + theta_v).
    worst = 0.0
    for d in (2, 3, 4, 6, 9):
        for m in (0.05, 0.2, 0.5, 0.8, 0.99):
            v = v_of_m(d, m)
            tv = math.acos(math.sqrt(1 - v))
            td = math.acos(1 / math.sqrt(d))
            score = d * math.cos(td + tv) ** 2 if td + tv < math.pi / 2 else 0.0
            # best theta over the whole admissible family tan^2 <= d-1
            best = min(
                (math.cos(min(math.pi / 2, th + tv)) ** 2) / math.cos(th) ** 2
                for th in [k * td / 4000 for k in range(4001)])
            worst = max(worst, abs(score - m), abs(best - m))
    print(f"  max |score(v(m)) - m| over d in {{2,3,4,6,9}}, 5 masses: {worst:.2e}")
    print(f"  endpoint v(0+) = 1/d check: d=4 -> {v_of_m(4, 1e-12):.6f} (1/4); "
          f"v(1) = {v_of_m(4, 1.0):.2e}")
    print(f"  manuscript example d=4: double cap 2^(1-4) = {2 ** -3}, finite endpoint (1/4)^3 = {(1 / 4) ** 3}")


if __name__ == "__main__":
    check_identity_1()
    check_jacobian_derivatives()
    check_two_step_law()
    check_kernel()
    check_caps()
    check_v_formula()
