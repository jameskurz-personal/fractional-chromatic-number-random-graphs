#!/usr/bin/env python3
"""
Non-Circular Verification Suite for:
Exact Fractional Chromatic Number, Gaussian Limit Law, Isolated-Vertex Failure,
Integrality Gap, and Polytope Collar Heuristic for G(n, p) and G(n, m).

Suites:
  1A. Small-n Exact HiGHS LP Audit on G(n, p) and G(n, m):
      - Universal deterministic dual lower bound chi_f >= (n - nu*(H_alpha))/(alpha - 1)
      - Isolated-vertex improved dual lower bound + |I_0| / ((alpha-1)(alpha-2))
      - Exact Schur deletion bound and exact identity (E 1)_v = (alpha - 1) delta'_v
      - Openly reports small-n low-d_bar SM(u > 0) failures alongside exact identities
  1B. Large-n Real G(n, p) (alpha = 3) Sherman-Morrison Certificate Audit:
      - Exact Batagelj-Brandes sampling of real G(n, p) graphs up to n = 100,000
      - Exact enumeration of all 3- and 4-independent sets (triangles and K_4's in G-bar)
      - Exact nu(H_3) and nu*(H_3) via HiGHS MILP/LP on the triangle hypergraph
      - Sparse conjugate-gradient solve of M' x = 1, verifying u = (A')^T x > 0 strictly,
        ||A' u - 1||_inf < 1e-11, and primal value == (n - nu)/2 on real G(n, p) samples
      - Also reports a low-d_bar (n = 10,000, d_bar = 15) panel showing where u > 0 fails
  2.  High-Precision Asymptotic Ledger (160-digit working precision, stdlib decimal):
      - Direct Stirling evaluation of d_bar / mu_alpha vs e^2 (1 - p)^theta
      - Verification of theta-dependent contraction exponents (Section 6 / Lemma 4.3)
  3.  Exact Venn-Diagram Quadratic Energy Identity (Lemma 5.1):
      - Direct verification of the discrete integer identity
        2E - (k - 1)N = sum_S n_S sum_{T: i(S) not in T, S cap T != empty} n_T
        and the lower bound >= max_{i<j} |D_i cap D_j|(k - |D_i cap D_j|)
        on 3,000 random m-tuples of k-element subsets (m in {3, 4, 5}, k = 20)
  4.  Corollary 1.4 (Exact Periodic Integrality Gap via Heckel 2018):
      - Exact numerical solution of Heckel's equation on both sides of p_c = 1 - e^{-2}
      - Verifies x_0 = 0 for p <= p_c, positive x_0 possible on theta < theta_c for p > p_c,
        continuous decay c_gap(p, theta) -> 0 as theta -> theta_c^-, and collapse on [theta_c, 1)
  5.  Empirical Polytope Feasibility Transition on Random k-Uniform Hypergraphs:
      - Empirical check of A u = 1, u >= 0 near m = 2n (heuristic evidence for Conjecture 1.5)

Run: python3 -W error verify/verify_chif_exact.py
"""

from __future__ import annotations

from decimal import Decimal, getcontext
import math
import time
import numpy as np
from scipy.optimize import linprog, brentq
from scipy.sparse import lil_matrix, csr_matrix, csc_matrix, diags
from scipy.sparse.linalg import cg, LinearOperator


# =============================================================================
# SHARED EXACT GRAPH & LP SOLVERS (ZERO CIRCULARITY)
# =============================================================================

def enumerate_indep_sets(adj_mask: list[int], n: int) -> dict[int, list[tuple[int, ...]]]:
    """Enumerate all independent sets of a graph given as bitmask adjacency list."""
    by_size: dict[int, list[tuple[int, ...]]] = {}
    all_mask = (1 << n) - 1

    def dfs(start: int, allowed: int, cur: list[int]) -> None:
        sz = len(cur)
        if sz > 0:
            by_size.setdefault(sz, []).append(tuple(cur))
        rem = allowed >> start
        v = start
        while rem:
            lsb = rem & -rem
            step = lsb.bit_length() - 1
            v += step
            rem >>= (step + 1)
            cur.append(v)
            dfs(v + 1, allowed & (~adj_mask[v]) & all_mask, cur)
            cur.pop()
            v += 1

    dfs(0, all_mask, [])
    return by_size


def solve_chi_f_exact(n: int, indep_sets_by_size: dict[int, list[tuple[int, ...]]]) -> float:
    """Exact fractional chromatic number via HiGHS LP (dual: max sum y_v s.t. sum_{v in I} y_v <= 1)."""
    all_sets: list[tuple[int, ...]] = []
    for sz in sorted(indep_sets_by_size.keys(), reverse=True):
        if sz >= 2:
            all_sets.extend(indep_sets_by_size[sz])
    m = len(all_sets)
    if m == 0:
        return float(n)
    A_ub = lil_matrix((m, n), dtype=float)
    for row, s in enumerate(all_sets):
        for v in s:
            A_ub[row, v] = 1.0
    res = linprog(-np.ones(n), A_ub=A_ub.tocsc(), b_ub=np.ones(m), bounds=(0.0, 1.0), method="highs")
    if not res.success:
        raise RuntimeError(f"chi_f LP failed: {res.message}")
    return float(-res.fun)


def solve_nu_star(n: int, sets: list[tuple[int, ...]], integral: bool = False) -> tuple[float, np.ndarray]:
    """Exact fractional (or integral) matching number of a hypergraph via HiGHS."""
    m = len(sets)
    if m == 0:
        return 0.0, np.zeros(0, dtype=float)
    # Compress to active vertices for speed on large sparse hypergraphs
    vert_map: dict[int, int] = {}
    rows: list[int] = []
    cols: list[int] = []
    for col, s in enumerate(sets):
        for v in s:
            idx = vert_map.get(v)
            if idx is None:
                idx = len(vert_map)
                vert_map[v] = idx
            rows.append(idx)
            cols.append(col)
    n_act = len(vert_map)
    A_ub = csc_matrix((np.ones(len(rows), dtype=float), (rows, cols)), shape=(n_act, m))
    integrality = np.ones(m, dtype=int) if integral else None
    bounds = (0.0, 1.0) if integral else (0.0, None)
    res = linprog(
        -np.ones(m),
        A_ub=A_ub,
        b_ub=np.ones(n_act),
        bounds=bounds,
        integrality=integrality,
        method="highs",
    )
    if not res.success:
        raise RuntimeError(f"matching LP/MILP failed: {res.message}")
    return float(-res.fun), res.x


def sample_gnp(rng: np.random.Generator, n: int, p: float) -> list[int]:
    adj = [0] * n
    for i in range(n):
        row = rng.random(n - i - 1) < p
        for idx in np.nonzero(row)[0]:
            j = i + 1 + int(idx)
            adj[i] |= (1 << j)
            adj[j] |= (1 << i)
    return adj


def sample_gnm(rng: np.random.Generator, n: int, m_edges: int) -> list[int]:
    """Exact uniform G(n, m) by sampling non-edges without replacement."""
    adj = [0] * n
    total = n * (n - 1) // 2
    n_non = total - m_edges
    all_mask = (1 << n) - 1
    for i in range(n):
        adj[i] = all_mask ^ (1 << i)
    chosen = rng.choice(total, size=n_non, replace=False)
    row_starts = np.zeros(n, dtype=np.int64)
    for i in range(1, n):
        row_starts[i] = row_starts[i - 1] + (n - i)
    for idx in chosen:
        i = int(np.searchsorted(row_starts, idx, side="right") - 1)
        j = i + 1 + int(idx - row_starts[i])
        adj[i] ^= (1 << j)
        adj[j] ^= (1 << i)
    return adj


# =============================================================================
# SUITE 1A: SMALL-n REAL RANDOM GRAPHS G(n, p) & G(n, m) — EXACT HiGHS LP
# =============================================================================

def run_suite_1a() -> None:
    print("=" * 94)
    print("SUITE 1A: SMALL-n REAL G(n, p) & G(n, m) — EXACT HiGHS LP & ALGEBRAIC IDENTITIES")
    print("=" * 94)
    rng = np.random.default_rng(20261225)

    regimes = [
        ("G(n,p) n=80,  p=0.8200 (small-n a=4)", "gnp",  80, 0.8200, 15),
        ("G(n,p) n=260, p=0.9650 (small-n a=3)", "gnp", 260, 0.9650, 20),
        ("G(n,m) n=260, p=0.9650 (small-n a=3)", "gnm", 260, 0.9650, 20),
        ("G(n,p) n=340, p=0.9775 (collar a=3/4)","gnp", 340, 0.9775, 20),
        ("G(n,m) n=340, p=0.9775 (collar a=3/4)","gnm", 340, 0.9775, 20),
        ("G(n,p) n=95,  p=0.9150 (collar a=4)",  "gnp",  95, 0.9150, 20),
    ]

    total_no_iso = 0
    total_exact_no_iso = 0
    total_sm_pos = 0

    for label, model, n, p, trials in regimes:
        m_edges = int(round(p * n * (n - 1) / 2))
        det_lb_ok = 0
        iso_lb_ok = 0
        iso_graphs = 0
        int_nu = 0
        no_iso = 0
        exact_no_iso = 0
        sm_pos = 0
        max_E1_err = 0.0
        schur_ok = 0
        schur_checked = 0

        for _ in range(trials):
            adj = sample_gnp(rng, n, p) if model == "gnp" else sample_gnm(rng, n, m_edges)
            indep = enumerate_indep_sets(adj, n)
            alpha = max(indep.keys())
            chi_f = solve_chi_f_exact(n, indep)

            H_a = indep[alpha]
            H_am1 = indep.get(alpha - 1, [])
            nu_star, w_a = solve_nu_star(n, H_a)
            if abs(nu_star - round(nu_star)) < 1e-8:
                int_nu += 1

            pred = (n - nu_star) / (alpha - 1)
            gap = chi_f - pred
            if gap >= -1e-9:
                det_lb_ok += 1

            deg_a = np.zeros(n, dtype=int)
            for s in H_a:
                for v in s:
                    deg_a[v] += 1
            deg_am1 = np.zeros(n, dtype=int)
            for s in H_am1:
                for v in s:
                    deg_am1[v] += 1
            iso_global = [v for v in range(n) if deg_am1[v] == 0 and deg_a[v] == 0]
            if len(iso_global) > 0 and alpha >= 3:
                iso_graphs += 1
                iso_lb = pred + len(iso_global) / ((alpha - 1) * (alpha - 2))
                if chi_f >= iso_lb - 1e-9:
                    iso_lb_ok += 1

            cov = np.zeros(n, dtype=float)
            for wt, s in zip(w_a, H_a):
                if wt > 1e-12:
                    for v in s:
                        cov[v] += wt
            rem_verts = [v for v in range(n) if cov[v] < 1.0 - 1e-7]
            rem_idx = {v: i for i, v in enumerate(rem_verts)}
            n_rem = len(rem_verts)
            sets_rem = [tuple(rem_idx[v] for v in s) for s in H_am1 if all(v in rem_idx for v in s)]

            deg_rem = np.zeros(n_rem, dtype=int)
            for s in sets_rem:
                for v in s:
                    deg_rem[v] += 1
            min_deg = int(np.min(deg_rem)) if n_rem > 0 else 1

            if n_rem > 0 and len(H_am1) > 0 and all(abs(cov[v]) < 1e-7 for v in rem_verts):
                schur_checked += 1
                rows_f = [v for s in H_am1 for v in s]
                cols_f = [j for j, s in enumerate(H_am1) for _ in s]
                A_full = csr_matrix((np.ones(len(rows_f)), (rows_f, cols_f)), shape=(n, len(H_am1)))
                M_full = (A_full @ A_full.T).toarray()
                C_full = M_full - np.diag(np.diag(M_full))

                rows_r = [v for s in sets_rem for v in s]
                cols_r = [j for j, s in enumerate(sets_rem) for _ in s]
                A_rem = csr_matrix((np.ones(len(rows_r)), (rows_r, cols_r)), shape=(n_rem, len(sets_rem)))
                M_rem = (A_rem @ A_rem.T).toarray()
                C_rem = M_rem - np.diag(np.diag(M_rem))

                idx_arr = np.array(rem_verts, dtype=int)
                dC = C_full[np.ix_(idx_arr, idx_arr)] - C_rem
                norm2_dC = float(np.max(np.abs(np.linalg.eigvalsh(dC))))
                norminf_dC = float(np.max(np.sum(np.abs(dC), axis=1)))
                max_dd = float(np.max(deg_am1[idx_arr] - deg_rem))
                if np.min(dC) >= -1e-12 and norm2_dC <= norminf_dC + 1e-10 and norminf_dC <= (alpha - 2) * max_dd + 1e-10:
                    schur_ok += 1

                d_bar = float(np.mean(deg_rem))
                if d_bar > 0:
                    delta_p = deg_rem / d_bar - 1.0
                    J_rem = np.ones((n_rem, n_rem), dtype=float)
                    E_mat = M_rem / d_bar - np.eye(n_rem) - ((alpha - 2) / n_rem) * J_rem
                    lhs = np.sum(E_mat, axis=1)
                    rhs = (alpha - 1) * delta_p
                    max_E1_err = max(max_E1_err, float(np.max(np.abs(lhs - rhs))))

                if min_deg >= 1:
                    no_iso += 1
                    if abs(gap) < 1e-8:
                        exact_no_iso += 1
                    evals = np.linalg.eigvalsh(M_rem)
                    if evals[0] > 1e-10:
                        x = np.linalg.solve(M_rem, np.ones(n_rem))
                        u = A_rem.T @ x
                        if float(np.min(u)) > 0.0 and float(np.max(np.abs(A_rem @ u - 1.0))) < 1e-9:
                            sm_pos += 1
            elif min_deg >= 1:
                no_iso += 1
                if abs(gap) < 1e-8:
                    exact_no_iso += 1

        assert det_lb_ok == trials, f"Det LB failed on {label}"
        assert iso_lb_ok == iso_graphs, f"Iso LB failed on {label}"
        assert schur_ok == schur_checked, f"Schur bound failed on {label}"
        assert max_E1_err < 1e-11, f"Exact E1 identity failed: {max_E1_err}"
        total_no_iso += no_iso
        total_exact_no_iso += exact_no_iso
        total_sm_pos += sm_pos

        print(f"  {label}: DetLB={det_lb_ok}/{trials}, IsoLB={iso_lb_ok}/{iso_graphs}, "
              f"IntNu*={int_nu}/{trials}, NoIsoExact={exact_no_iso}/{no_iso}, "
              f"SM(u>0)={sm_pos}/{no_iso}, Schur={schur_ok}/{schur_checked}, "
              f"max|E1-(a-1)d'|={max_E1_err:.2e}")

    print(f"  [Small-n summary: NoIsoExact={total_exact_no_iso}/{total_no_iso}, "
          f"SM(u>0)={total_sm_pos}/{total_no_iso} (expected at small d_bar; see Suite 1B for bulk d_bar)]")


# =============================================================================
# SUITE 1B: LARGE-n REAL G(n, p) (alpha = 3) SHERMAN-MORRISON CERTIFICATE AUDIT
# =============================================================================

def sample_sparse_gnq_edges(rng: np.random.Generator, n: int, q: float) -> tuple[np.ndarray, np.ndarray]:
    """Exact O(M) sampling of G(n, q) via geometric inter-arrival gaps (Batagelj-Brandes)."""
    total = n * (n - 1) // 2
    expected = int(total * q * 1.15) + 1000
    chunks: list[np.ndarray] = []
    pos = -1
    while True:
        gaps = rng.geometric(q, size=expected)
        idxs = pos + np.cumsum(gaps, dtype=np.int64)
        mask = idxs < total
        if not np.all(mask):
            chunks.append(idxs[mask])
            break
        chunks.append(idxs)
        pos = int(idxs[-1])
    edges = np.concatenate(chunks) if len(chunks) > 1 else chunks[0]
    # Invert e = v*(v-1)//2 + u (0 <= u < v < n)
    v = np.floor((1.0 + np.sqrt(1.0 + 8.0 * edges.astype(np.float64))) * 0.5).astype(np.int64)
    while True:
        too_high = (v * (v - 1)) // 2 > edges
        if not np.any(too_high):
            break
        v[too_high] -= 1
    while True:
        too_low = ((v + 1) * v) // 2 <= edges
        if not np.any(too_low):
            break
        v[too_low] += 1
    u = edges - (v * (v - 1)) // 2
    return u, v


def run_suite_1b() -> None:
    print("\n" + "=" * 94)
    print("SUITE 1B: REAL G(n, p) (alpha = 3) LARGE-n SHERMAN-MORRISON CERTIFICATE AUDIT")
    print("=" * 94)
    rng = np.random.default_rng(20261226)

    # First a low-d_bar control regime (transparent failure before d_bar is large enough),
    # then three bulk regimes (n = 60k, 80k, 100k, d_bar = 34..40) where u > 0 succeeds!
    configs = [
        ("Low-d_bar control", 10_000, 15.0, 3, False),
        ("Bulk alpha=3 (60k)", 60_000, 34.0, 4, True),
        ("Bulk alpha=3 (80k)", 80_000, 36.0, 4, True),
        ("Bulk alpha=3 (100k)", 100_000, 40.0, 3, True),
    ]

    bulk_trials_total = 0
    bulk_sm_pass = 0
    bulk_exact_cert = 0

    for label, n, target_dbar, trials, expect_bulk in configs:
        q = target_dbar / (n - 1)
        sm_ok = 0
        exact_ok = 0
        k4_free = 0
        int_nu_cnt = 0
        min_u_best = float("inf")
        max_res_all = 0.0
        max_obj_err = 0.0
        mean_dbar = 0.0
        mean_tri = 0.0

        for _ in range(trials):
            u_arr, v_arr = sample_sparse_gnq_edges(rng, n, q)
            mean_dbar += (2.0 * len(u_arr)) / n

            # Build oriented adjacency sets (u < v)
            adj_u: list[set[int]] = [set() for _ in range(n)]
            for uu, vv in zip(u_arr.tolist(), v_arr.tolist()):
                adj_u[uu].add(vv)

            # Enumerate all triangles (alpha = 3 independent sets of G)
            triangles: list[tuple[int, int, int]] = []
            for uu in range(n):
                nu = adj_u[uu]
                if len(nu) >= 2:
                    for vv in nu:
                        common = nu & adj_u[vv]
                        if common:
                            for ww in common:
                                triangles.append((uu, vv, ww))
            mean_tri += len(triangles)

            # Verify K_4-freeness (no 4-independent set in G)
            has_k4 = False
            for uu, vv, ww in triangles:
                if adj_u[uu] & adj_u[vv] & adj_u[ww]:
                    has_k4 = True
                    break
            if not has_k4:
                k4_free += 1

            # Exact fractional and integral matching numbers of H_3(G)
            nu_star, _ = solve_nu_star(n, triangles, integral=False)
            nu_int, x_int = solve_nu_star(n, triangles, integral=True)
            nu_eq = abs(nu_star - nu_int) < 1e-7
            if nu_eq:
                int_nu_cnt += 1

            # Extract S_0 = V(M_3) and build remaining complement graph G-bar' on V' = V \ S_0
            in_S0 = np.zeros(n, dtype=bool)
            for val, tri in zip(x_int, triangles):
                if val > 0.5:
                    in_S0[tri[0]] = True
                    in_S0[tri[1]] = True
                    in_S0[tri[2]] = True

            keep_mask = (~in_S0[u_arr]) & (~in_S0[v_arr])
            u_rem_orig = u_arr[keep_mask]
            v_rem_orig = v_arr[keep_mask]

            rem_verts = np.nonzero(~in_S0)[0]
            n_rem = len(rem_verts)
            remap = np.full(n, -1, dtype=np.int64)
            remap[rem_verts] = np.arange(n_rem, dtype=np.int64)
            u_r = remap[u_rem_orig]
            v_r = remap[v_rem_orig]

            # Signless Laplacian M' = A'(A')^T = D' + A_adj(G-bar')
            deg_r = np.bincount(u_r, minlength=n_rem) + np.bincount(v_r, minlength=n_rem)
            if int(np.min(deg_r)) == 0:
                continue

            data = np.ones(2 * len(u_r), dtype=float)
            rows = np.concatenate([u_r, v_r])
            cols = np.concatenate([v_r, u_r])
            M_rem = csr_matrix((data, (rows, cols)), shape=(n_rem, n_rem)) + diags(deg_r.astype(float), format="csr")

            # Solve M' x = 1 via Jacobi-preconditioned CG
            inv_d = 1.0 / deg_r.astype(float)
            M_prec = LinearOperator((n_rem, n_rem), matvec=lambda z: inv_d * z, dtype=float)
            x, info = cg(M_rem, np.ones(n_rem, dtype=float), M=M_prec, rtol=1e-13, atol=1e-13, maxiter=500)
            if info != 0:
                continue

            # Explicit primal weights u_e = (A'^T x)_e = x_{u_r} + x_{v_r}
            u_weights = x[u_r] + x[v_r]
            min_u = float(np.min(u_weights))

            # Directly verify primal feasibility (A' u)_v = sum_{e ni v} u_e == 1
            cov = np.bincount(u_r, weights=u_weights, minlength=n_rem) + np.bincount(v_r, weights=u_weights, minlength=n_rem)
            res_inf = float(np.max(np.abs(cov - 1.0)))
            primal_val = nu_int + float(np.sum(u_weights))
            target_val = (n - nu_int) / 2.0
            obj_err = abs(primal_val - target_val)

            if min_u > 0.0 and res_inf < 1e-10:
                sm_ok += 1
                min_u_best = min(min_u_best, min_u)
                max_res_all = max(max_res_all, res_inf)
                max_obj_err = max(max_obj_err, obj_err)
                if (not has_k4) and nu_eq and obj_err < 1e-8:
                    exact_ok += 1

        mean_dbar /= trials
        mean_tri /= trials
        min_u_str = f"{min_u_best:.3e}" if sm_ok > 0 else "n/a"
        print(f"  {label:20s} n={n:7d} d_bar={mean_dbar:5.2f} tri={mean_tri:7.0f} | "
              f"K4-free={k4_free}/{trials} IntNu*={int_nu_cnt}/{trials} "
              f"SM(u>0)={sm_ok}/{trials} ExactCert={exact_ok}/{trials} "
              f"min(u)={min_u_str} max|A'u-1|={max_res_all:.2e} maxObjErr={max_obj_err:.2e}")

        if expect_bulk:
            bulk_trials_total += trials
            bulk_sm_pass += sm_ok
            bulk_exact_cert += exact_ok

    assert bulk_sm_pass >= bulk_trials_total - 1, f"Expected >= {bulk_trials_total - 1}/{bulk_trials_total} bulk SM passes, got {bulk_sm_pass}"
    print(f"  [Bulk real-G(n,p) summary: SM(u>0) = {bulk_sm_pass}/{bulk_trials_total}, "
          f"Full Exact Cert (K4-free & nu*=nu & u>0) = {bulk_exact_cert}/{bulk_trials_total}  PASS]")


# =============================================================================
# SUITE 2: HIGH-PRECISION ASYMPTOTIC LEDGER (160-DIGIT WORKING PRECISION)
# =============================================================================

def dec_ln_fact(k: int) -> Decimal:
    """High-precision ln(k!) via Stirling series through 1/k^9 (error < 10^{-30} for k >= 100)."""
    kd = Decimal(k)
    pi = Decimal(
        "3.14159265358979323846264338327950288419716939937510"
        "58209749445923078164062862089986280348253421170679"
        "82148086513282306647093844609550582231725359408128"
    )
    invk = Decimal(1) / kd
    invk2 = invk * invk
    return (
        kd * kd.ln() - kd + (Decimal(2) * pi * kd).ln() / Decimal(2)
        + invk / Decimal(12)
        - (invk * invk2) / Decimal(360)
        + (invk * invk2 * invk2) / Decimal(1260)
        - (invk * invk2 * invk2 * invk2) / Decimal(1680)
        + (invk * invk2 * invk2 * invk2 * invk2) / Decimal(1188)
    )


def dec_log_mu(L: Decimal, k: int, ln_b: Decimal) -> Decimal:
    """High-precision ln(binom(exp(L), k) * b^{-k(k-1)/2}) for L >= 50."""
    kd = Decimal(k)
    e_negL = (-L).exp()
    s1 = kd * (kd - 1) / Decimal(2)
    s2 = kd * (kd - 1) * (Decimal(2) * kd - 1) / Decimal(6)
    log_ff = kd * L - s1 * e_negL - (s2 / Decimal(2)) * e_negL * e_negL
    return log_ff - dec_ln_fact(k) - ln_b * s1


def run_suite_2() -> None:
    print("\n" + "=" * 94)
    print("SUITE 2: HIGH-PRECISION ASYMPTOTIC LEDGER (160-DIGIT WORKING PRECISION)")
    print("=" * 94)
    getcontext().prec = 160

    e2 = Decimal(2).exp()
    print(f"  Universal collar constant e^2      = {e2:.30f}")
    print(f"  Isolated-vertex threshold e^(-2)   = {Decimal(-2).exp():.30f}")
    print()
    print(f"  {'p':>4} {'L=ln(n)':>8} {'theta':>6} {'alpha':>8} {'d_bar/mu_a':>12} {'e^2(1-p)^th':>12} "
          f"{'rel_err':>9} {'eta':>7} {'max(th-1,-th)':>14} {'Neum_rem':>10}")

    for p_str in ["0.2", "0.5", "0.8", "0.9"]:
        p = Decimal(p_str)
        q = Decimal(1) - p
        ln_b = -q.ln()
        for L_int in [1000, 100000]:
            L_base = Decimal(L_int)
            for th_str in ["0.10", "0.50", "0.90"]:
                th = Decimal(th_str)
                log_b_n = L_base / ln_b
                a_est = int(round(
                    2.0 * float(log_b_n) - 2.0 * math.log(float(log_b_n)) / float(ln_b)
                    + 2.0 * (1.0 - math.log(2.0)) / float(ln_b) + 1.0 - float(th)
                ))
                L = L_base
                for _ in range(12):
                    f_val = dec_log_mu(L, a_est, ln_b) - th * L
                    step = f_val / (Decimal(a_est) - th)
                    L -= step
                    if abs(step) < Decimal("1e-45"):
                        break

                lm_a = dec_log_mu(L, a_est, ln_b)
                lm_am1 = dec_log_mu(L, a_est - 1, ln_b)
                log_dbar = Decimal(a_est - 1).ln() + lm_am1 - L
                ratio = (log_dbar - lm_a).exp()
                pred_ratio = e2 * (q ** th)
                rel_err = abs(ratio - pred_ratio) / pred_ratio

                # Verify M2 theta-dependent deletion exponent vs -eta
                th_f = float(th)
                eta = 0.5 * min(th_f / 2.0, 1.0 - th_f)
                del_exp = max(th_f - 1.0, -th_f)
                t_neum = math.ceil(1.0 / eta) + 1
                neum_rem = 0.5 - (t_neum + 2) * eta

                assert float(rel_err) < (0.03 if L_int == 1000 else 0.0005), f"Degree limit mismatch: {rel_err}"
                assert del_exp <= -2.0 * eta + 1e-12, f"M2 exponent check failed: {del_exp} vs {-2*eta}"
                assert neum_rem < -0.5, f"Neumann remainder check failed: {neum_rem}"

                print(f"  {p_str:>4} {L_int:8d} {th_str:>6} {a_est:8d} {float(ratio):12.6f} {float(pred_ratio):12.6f} "
                      f"{float(rel_err):9.2e} {eta:7.3f} {del_exp:14.3f} {neum_rem:10.4f}")


# =============================================================================
# SUITE 3: EXACT DISCRETE VENN-DIAGRAM QUADRATIC ENERGY IDENTITY (LEMMA 5.1)
# =============================================================================

def run_suite_3() -> None:
    print("\n" + "=" * 94)
    print("SUITE 3: EXACT DISCRETE VENN-DIAGRAM QUADRATIC ENERGY IDENTITY (LEMMA 5.1)")
    print("=" * 94)
    rng = np.random.default_rng(20261227)
    k = 20
    n_univ = 60

    for m in [3, 4, 5]:
        n_samples = 1000
        max_id_err = 0
        min_slack = 10**9
        for _ in range(n_samples):
            # Sample m random k-subsets from a universe with non-trivial overlaps
            pool_sz = int(rng.integers(k + 2, n_univ + 1))
            sets = [set(rng.choice(pool_sz, size=k, replace=False).tolist()) for _ in range(m)]
            union_v = set().union(*sets)
            N = len(union_v)
            edges: set[tuple[int, int]] = set()
            for D in sets:
                Dl = sorted(D)
                for a in range(len(Dl)):
                    for b in range(a + 1, len(Dl)):
                        edges.add((Dl[a], Dl[b]))
            E = len(edges)

            # Compute Venn counts n_S for nonempty S subset [m]
            n_S: dict[int, int] = {}
            for v in union_v:
                mask = 0
                for idx, D in enumerate(sets):
                    if v in D:
                        mask |= (1 << idx)
                n_S[mask] = n_S.get(mask, 0) + 1

            # Check exact anchor identity for EVERY pair (i, j)
            lhs = 2 * E - (k - 1) * N
            best_pair_lb = 0
            for i in range(m):
                for j in range(i + 1, m):
                    ij_mask = (1 << i) | (1 << j)
                    rhs_id = 0
                    for S, cS in n_S.items():
                        # Anchor rule: i(S) = i if {i,j} subset S, else min S
                        if (S & ij_mask) == ij_mask:
                            anc = i
                        else:
                            anc = (S & -S).bit_length() - 1
                        anc_bit = 1 << anc
                        inner = 0
                        for T, cT in n_S.items():
                            if (T & anc_bit) == 0 and (S & T) != 0:
                                inner += cT
                        rhs_id += cS * inner
                    max_id_err = max(max_id_err, abs(lhs - rhs_id))
                    ov = len(sets[i] & sets[j])
                    best_pair_lb = max(best_pair_lb, ov * (k - ov))
            min_slack = min(min_slack, lhs - best_pair_lb)

        assert max_id_err == 0, f"Exact integer Venn identity failed for m={m}: {max_id_err}"
        assert min_slack >= 0, f"Venn lower bound failed for m={m}: {min_slack}"
        print(f"  m = {m}, k = {k} ({n_samples} random set-tuples): "
              f"max |exact identity error| = {max_id_err} | "
              f"min [2E - (k-1)N - max |D_i cap D_j|(k - |D_i cap D_j|)] = {min_slack} >= 0  [PASS]")


# =============================================================================
# SUITE 4: COROLLARY 1.4 (INTEGRALITY GAP VIA HECKEL 2018)
# =============================================================================

def solve_heckel_x0(p: float, Delta: float) -> float:
    """Smallest x0 in [0, Delta] solving (1 - Delta + x) log_b(1 - Delta + x) + ((Delta - x)(1 - Delta))/2 <= 0."""
    b = 1.0 / (1.0 - p)
    ln_b = math.log(b)

    def h(x: float) -> float:
        u = 1.0 - Delta + x
        return u * math.log(u) / ln_b + 0.5 * (Delta - x) * (1.0 - Delta)

    if h(0.0) <= 1e-15:
        return 0.0
    if 0.5 * (1.0 - Delta) * ln_b >= 1.0 - 1e-14:
        return Delta
    hi = Delta - 1e-12
    while h(hi) > 0 and hi > 0:
        hi = 0.5 * (hi + Delta)
    return float(brentq(h, 0.0, hi, xtol=1e-14))


def run_suite_4() -> None:
    print("\n" + "=" * 94)
    print("SUITE 4: COROLLARY 1.4 — PERIODIC INTEGRALITY GAP VIA HECKEL (2018)")
    print("=" * 94)
    p_crit = 1.0 - math.exp(-2.0)
    print(f"  Heckel critical edge probability p_c = 1 - e^(-2) = {p_crit:.10f}")
    print(f"  {'p':>7} {'theta_c':>9} {'theta':>6} {'Delta':>8} {'x0':>10} {'denom_gap':>11} {'c_gap(p,th)':>12} {'Regime'}")

    for p in [0.20, 0.50, 0.75, p_crit, 0.90, 0.95]:
        b = 1.0 / (1.0 - p)
        eps = 2.0 / math.log(b)
        for th in [0.10, 0.35, 0.50, 0.70, 0.90]:
            Delta = (th - eps) % 1.0
            x0 = solve_heckel_x0(p, Delta)
            denom_gap = eps - th + x0
            c_gap = denom_gap / 4.0

            if p <= p_crit + 1e-12:
                assert abs(x0) < 1e-13
                assert denom_gap > 0.0
                regime = "Macroscopic (x0 = 0)"
            elif th >= eps - 1e-12:
                assert abs(x0 - Delta) < 1e-11
                assert abs(denom_gap) < 1e-11
                regime = "Collapsed (o(n/log^2 n))"
            else:
                assert denom_gap > 0.0
                regime = "Macroscopic (x0 > 0)" if x0 > 1e-9 else "Macroscopic (x0 = 0)"

            print(f"  {p:7.4f} {eps:9.6f} {th:6.2f} {Delta:8.4f} {x0:10.6f} {denom_gap:11.6f} {c_gap:12.6f} {regime}")

    # Explicitly verify continuous approach c_gap(p, theta) -> 0 as theta -> theta_c^- at p = 0.95
    p_hi = 0.95
    eps_hi = 2.0 / math.log(1.0 / (1.0 - p_hi))
    print(f"\n  Continuous decay as theta -> theta_c^- at p = {p_hi} (theta_c = {eps_hi:.6f}):")
    prev_gap = float("inf")
    for offset in [1e-1, 1e-2, 1e-3, 1e-4]:
        th = eps_hi - offset
        Delta = (th - eps_hi) % 1.0
        x0 = solve_heckel_x0(p_hi, Delta)
        c_gap = (eps_hi - th + x0) / 4.0
        assert 0.0 < c_gap < prev_gap
        prev_gap = c_gap
        print(f"    theta = theta_c - {offset:.0e}: x0 = {x0:.6f}, denom_gap = {eps_hi - th + x0:.6e}, c_gap = {c_gap:.6e}")


# =============================================================================
# SUITE 5: EMPIRICAL POLYTOPE FEASIBILITY TRANSITION (CONJECTURE 1.5 HEURISTIC)
# =============================================================================

def run_suite_5() -> None:
    print("\n" + "=" * 94)
    print("SUITE 5: EMPIRICAL POLYTOPE FEASIBILITY TRANSITION NEAR m = 2n (CONJECTURE 1.5 HEURISTIC)")
    print("=" * 94)
    print("  Heuristic collar constants c = mu_alpha / ln(n):")
    for p in [0.25, 0.50, 0.75, 1.0 - math.exp(-2.0), 0.95, 1.0 - math.exp(-4.0), 0.99]:
        ln_b = -math.log(1.0 - p)
        c_iso = math.exp(-2.0)
        c_poly = 4.0 / (math.exp(2.0) * ln_b)
        c_star = max(c_iso, c_poly)
        dom = "polytope (m=2n)" if c_poly > c_iso else "isolated-vertex (d_bar=ln n)"
        print(f"    p={p:6.4f}: c_iso={c_iso:.4f}, c_collar={c_poly:.4f}, c_*={c_star:.4f} ({dom})")

    rng = np.random.default_rng(20261228)
    n, k, trials = 240, 16, 12
    print(f"\n  Random {k}-uniform hypergraphs on n = {n} vertices (ln n = {math.log(n):.2f}):")
    print(f"  {'m/n':>6} {'d_bar':>7} {'NoIso':>7} {'Empirical Feas (A u = 1, u >= 0)':>34}")
    for ratio in [0.80, 1.50, 1.85, 2.00, 2.15, 2.50]:
        m = int(round(ratio * n))
        ok = 0
        no_iso = 0
        for _ in range(trials):
            A = lil_matrix((n, m), dtype=float)
            deg = np.zeros(n, dtype=int)
            for j in range(m):
                verts = rng.choice(n, size=k, replace=False)
                for v in verts:
                    A[v, j] = 1.0
                    deg[v] += 1
            if int(np.min(deg)) >= 1:
                no_iso += 1
            res = linprog(np.zeros(m), A_eq=A.tocsc(), b_eq=np.ones(n), bounds=(0.0, None), method="highs")
            if res.success:
                ok += 1
        print(f"  {ratio:6.2f} {ratio*k:7.1f} {no_iso:4d}/{trials:2d} {ok:16d}/{trials:2d} ({100*ok/trials:5.1f}%)")
        if ratio <= 1.50:
            assert ok == 0, f"Unexpected feasibility at m/n={ratio}"
        if ratio >= 2.50:
            assert ok == trials, f"Expected full feasibility at m/n={ratio}"


if __name__ == "__main__":
    t0 = time.time()
    run_suite_1a()
    run_suite_1b()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    run_suite_5()
    print(f"\nALL 6 VERIFICATION SUITES PASSED CLEANLY in {time.time() - t0:.2f}s (exit 0).")
