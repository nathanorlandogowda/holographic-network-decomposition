"""
Unified Independent Exact-Arithmetic and LP Verification Suite for:
  "Network Decomposition into Extremal Rays of the Holographic Entropy Cone Holds If and Only If n <= 4"

Verifies all 8 suites from scratch:
  Part I (n = 4 Proof, Polynomial-Time LP, and G_9 Spider-Packing Obstruction):
    Suite 1: Direct constructive proof execution (asymmetric K_4 locking multiflow + conformal path
             filtering inside L_{ij} + sequential 6-pair peeling) across 100 mixed networks.
    Suite 2: Compact O(|E|)-variable polynomial-size LP across all 133 connected Atlas graphs on
             n in {5, 6}, 8 famous non-planar/symmetric topologies, and 20 boundary-subset contractions.
    Suite 3: Half-integrality MILP census across strictly mixed integer-weighted four-terminal networks.
    Suite 4: Exact rational verification of G_9 (S(i)=3, S(ij)=6, w_r=3; edge-disjoint 4-spider
             optimum = 2 < 3; center-routed 4-walk optimum = 8/3 < 3, all 16 edges saturated to 1).
  Part II (n >= 5 Planar Bipartite Counterexamples H_9(d) and H_{n+4}):
    Suite 5: Exact rational verification of H_9(d) (planarity, bipartiteness, 255-cut entropies for
             d in {1, 7/6, 4/3, 2}, 2-ray face uniqueness over all 20 rays of C_5, U/W cut covers,
             and exact sharp S_3-symmetric decomposition at d = 4/3).
    Suite 6: Exact 255-cut LP verification of t*(H_9(1)) = 1/12, t*(H_9(4/3)) = 0, strict
             edge-minimality across all 13 single-edge deletions, subdivision invariance (t* = 1/12),
             and related bipartite obstructions G_9^(5) (t* = 1/18) and G_10 (t* = 1/39).
    Suite 7: Minimality check over all 112 connected 6-vertex and 853 connected 7-vertex Graph Atlas
             graphs at n = 5 (all 965 decompose with t* = 0).
    Suite 8: Exact verification of the connected planar bipartite lift H_{n+4} (and its
             independent-boundary bridge subdivision) for n = 6, 7.
"""

import itertools
import random
import time
from fractions import Fraction
import networkx as nx
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import lil_matrix

PAIRS_4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

G9_EDGES = [
    (0, 4), (0, 5), (0, 6),
    (1, 4), (1, 5), (1, 7),
    (2, 4), (2, 6), (2, 7),
    (3, 5), (3, 6), (3, 7),
    (4, 8), (5, 8), (6, 8), (7, 8),
]

H9_EDGES = [
    (0, 5), (0, 6),
    (1, 5), (1, 7),
    (2, 6), (2, 7),
    (4, 5), (4, 6), (4, 7),
    (8, 5), (8, 6), (8, 7),
    (3, 8),
]

G9_5_EDGES = [
    (0, 3), (0, 5), (0, 6),
    (1, 3), (1, 5), (1, 7),
    (2, 3), (2, 6), (2, 7),
    (4, 5), (4, 6), (4, 7),
    (3, 8), (5, 8), (6, 8), (7, 8),
]

G10_EDGES = [
    (0, 5), (0, 6), (0, 7),
    (1, 5), (1, 6), (1, 8),
    (2, 5), (2, 7), (2, 8),
    (4, 6), (4, 7), (4, 8),
    (5, 9), (6, 9), (7, 9), (8, 9),
    (3, 5),
]

CUTS_5 = [m for m in range(1, 31) if (m & 1) == 1]
CUT_IDX_5 = {m: i for i, m in enumerate(CUTS_5)}


def exact_entropies_4(n, edges_w, tol=1e-9):
    u_arr = np.array([e[0] for e in edges_w], dtype=np.int32)
    v_arr = np.array([e[1] for e in edges_w], dtype=np.int32)
    w_arr = np.array([float(e[2]) for e in edges_w], dtype=np.float64)
    masks = (np.arange(1 << (n - 1), dtype=np.int32) << 1) | 1
    tpat = masks & 15
    valid = np.where(tpat != 15)[0]
    vm, vt = masks[valid], tpat[valid]
    cross = (((vm[:, None] >> u_arr[None, :]) & 1) ^ ((vm[:, None] >> v_arr[None, :]) & 1)).astype(np.float64)
    cvals = cross @ w_arr

    s, mcuts = {}, {}
    for pat, key in [(1, "0"), (13, "1"), (11, "2"), (7, "3"), (3, "01"), (5, "02"), (9, "03")]:
        idx = np.where(vt == pat)[0]
        vals = cvals[idx]
        mv = float(np.min(vals))
        s[key] = mv
        mcuts[key] = [int(vm[i]) for i in idx[vals <= mv + tol]]

    I_pair = {
        (0, 1): s["0"] + s["1"] - s["01"],
        (0, 2): s["0"] + s["2"] - s["02"],
        (0, 3): s["0"] + s["3"] - s["03"],
        (1, 2): s["1"] + s["2"] - s["03"],
        (1, 3): s["1"] + s["3"] - s["02"],
        (2, 3): s["2"] + s["3"] - s["01"],
    }
    I3 = s["0"] + s["1"] + s["2"] + s["3"] - s["01"] - s["02"] - s["03"]
    return s, I_pair, I3, mcuts


def pair_cut_key(a, b):
    if 0 in (a, b):
        return f"0{b if a == 0 else a}"
    comp = [x for x in range(4) if x not in (a, b)]
    return f"0{comp[1] if comp[0] == 0 else comp[0]}"


def solve_asymmetric_k4_multiflow(n, edges_w, pair):
    _, I_pair, I3, _ = exact_entropies_4(n, edges_w)
    wr = -0.5 * I3
    p0, p1 = pair
    q0, q1 = [x for x in range(4) if x not in pair]
    pair_s = (min(p0, p1), max(p0, p1))
    opp_s = (min(q0, q1), max(q0, q1))

    demands = {pr: 0.5 * I_pair[pr] + (wr if pr in (pair_s, opp_s) else 0.0) for pr in PAIRS_4}
    m = len(edges_w)
    num_vars = 12 * m
    c_obj = np.ones(num_vars)

    A_eq = lil_matrix((6 * (n - 1), num_vars))
    b_eq = np.zeros(6 * (n - 1))
    row = 0
    for k, (a, b) in enumerate(PAIRS_4):
        off = 2 * k * m
        for v in range(n):
            if v == b:
                continue
            for e, (u, w, _) in enumerate(edges_w):
                if u == v:
                    A_eq[row, off + 2 * e] += 1.0
                    A_eq[row, off + 2 * e + 1] -= 1.0
                elif w == v:
                    A_eq[row, off + 2 * e] -= 1.0
                    A_eq[row, off + 2 * e + 1] += 1.0
            if v == a:
                b_eq[row] = demands[(a, b)]
            row += 1

    A_ub = lil_matrix((m, num_vars))
    b_ub = np.zeros(m)
    for e, (_, _, cap) in enumerate(edges_w):
        for k in range(6):
            off = 2 * k * m
            A_ub[e, off + 2 * e] = 1.0
            A_ub[e, off + 2 * e + 1] = 1.0
        b_ub[e] = cap

    res = linprog(c_obj, A_ub=A_ub.tocsc(), b_ub=b_ub, A_eq=A_eq.tocsc(), b_eq=b_eq, bounds=(0.0, None), method="highs")
    assert res.success, f"Asymmetric K_4 multiflow infeasible: {res.message}"

    k_t = PAIRS_4.index(pair_s)
    off = 2 * k_t * m
    sgn = 1.0 if (p0, p1) == pair_s else -1.0
    return [sgn * float(res.x[off + 2 * e] - res.x[off + 2 * e + 1]) for e in range(m)]


def conformal_path_decomposition(edges_w, f_signed, src, snk):
    G = nx.DiGraph()
    for e_idx, (u, v, _) in enumerate(edges_w):
        val = f_signed[e_idx]
        if val > 1e-11:
            G.add_edge(u, v, flow=val, idx=e_idx)
        elif val < -1e-11:
            G.add_edge(v, u, flow=-val, idx=e_idx)
    paths = []
    while True:
        try:
            vp = nx.shortest_path(G, src, snk)
        except (nx.NetworkXNoPath, nx.NodeNotFound):
            break
        b = min(G[vp[i]][vp[i + 1]]["flow"] for i in range(len(vp) - 1))
        ep = [G[vp[i]][vp[i + 1]]["idx"] for i in range(len(vp) - 1)]
        paths.append((b, vp, ep))
        for i in range(len(vp) - 1):
            u, v = vp[i], vp[i + 1]
            G[u][v]["flow"] -= b
            if G[u][v]["flow"] <= 1e-11:
                G.remove_edge(u, v)
    return paths


def solve_compact_polynomial_lp(n, edges_w, scale=1, integer_pairwise=False):
    s, I_pair, I3, _ = exact_entropies_4(n, edges_w)
    wr = -0.5 * I3
    m = len(edges_w)
    num_vars = 26 * m
    c_obj = np.zeros(num_vars)
    c_obj[:12 * m] = 1.0

    eq_rows, eq_rhs = [], []
    for k, (a, b) in enumerate(PAIRS_4):
        off = 2 * k * m
        w_val = scale * 0.5 * I_pair[(a, b)]
        for v in range(n):
            if v == b:
                continue
            r = []
            for e, (u, w, _) in enumerate(edges_w):
                if u == v:
                    r.extend([(off + 2 * e, 1.0), (off + 2 * e + 1, -1.0)])
                elif w == v:
                    r.extend([(off + 2 * e, -1.0), (off + 2 * e + 1, 1.0)])
            eq_rows.append(r)
            eq_rhs.append(w_val if v == a else 0.0)

    res_specs = [
        ({0}, {1, 2, 3}, scale * wr),
        ({1}, {0, 2, 3}, scale * wr),
        ({2}, {0, 1, 3}, scale * wr),
        ({3}, {0, 1, 2}, scale * wr),
        ({0, 1}, {2, 3}, scale * 2.0 * wr),
        ({0, 2}, {1, 3}, scale * 2.0 * wr),
        ({0, 3}, {1, 2}, scale * 2.0 * wr),
    ]
    for idx, (S_set, T_set, val) in enumerate(res_specs):
        off = (12 + 2 * idx) * m
        for v in range(n):
            if v in S_set or v in T_set:
                continue
            r = []
            for e, (u, w, _) in enumerate(edges_w):
                if u == v:
                    r.extend([(off + 2 * e, 1.0), (off + 2 * e + 1, -1.0)])
                elif w == v:
                    r.extend([(off + 2 * e, -1.0), (off + 2 * e + 1, 1.0)])
            eq_rows.append(r)
            eq_rhs.append(0.0)
        r = []
        for e, (u, w, _) in enumerate(edges_w):
            iu, iw = u in S_set, w in S_set
            if iu and not iw:
                r.extend([(off + 2 * e, 1.0), (off + 2 * e + 1, -1.0)])
            elif iw and not iu:
                r.extend([(off + 2 * e, -1.0), (off + 2 * e + 1, 1.0)])
        eq_rows.append(r)
        eq_rhs.append(val)

    A_eq = lil_matrix((len(eq_rows), num_vars))
    for ri, r in enumerate(eq_rows):
        for ci, val in r:
            A_eq[ri, ci] += val
    b_eq = np.array(eq_rhs)

    A_ub = lil_matrix((7 * m, num_vars))
    b_ub = np.zeros(7 * m)
    row = 0
    for idx in range(7):
        hoff = (12 + 2 * idx) * m
        for e, (_, _, cap) in enumerate(edges_w):
            for k in range(6):
                foff = 2 * k * m
                A_ub[row, foff + 2 * e] = 1.0
                A_ub[row, foff + 2 * e + 1] = 1.0
            A_ub[row, hoff + 2 * e] = 1.0
            A_ub[row, hoff + 2 * e + 1] = 1.0
            b_ub[row] = scale * cap
            row += 1

    lb = np.zeros(num_vars)
    ub = np.full(num_vars, np.inf)
    for k, (a, b) in enumerate(PAIRS_4):
        off = 2 * k * m
        other_t = {0, 1, 2, 3} - {a, b}
        for e, (u, w, _) in enumerate(edges_w):
            if u in other_t or w in other_t:
                ub[off + 2 * e] = 0.0
                ub[off + 2 * e + 1] = 0.0

    if integer_pairwise:
        integ = np.zeros(num_vars, dtype=int)
        integ[:12 * m] = 1
        res = milp(
            c_obj,
            integrality=integ,
            bounds=Bounds(lb, ub),
            constraints=[
                LinearConstraint(A_eq.tocsc(), b_eq, b_eq),
                LinearConstraint(A_ub.tocsc(), -np.inf, b_ub),
            ],
        )
        return res.success, None
    bounds = list(zip(lb.tolist(), [None if np.isinf(x) else x for x in ub.tolist()]))
    res = linprog(c_obj, A_ub=A_ub.tocsc(), b_ub=b_ub, A_eq=A_eq.tocsc(), b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        return False, None
    sub_caps = {}
    total_pair = np.zeros(m)
    for k, pr in enumerate(PAIRS_4):
        off = 2 * k * m
        cap_k = np.array([res.x[off + 2 * e] + res.x[off + 2 * e + 1] for e in range(m)])
        sub_caps[pr] = cap_k
        total_pair += cap_k
    sub_caps["r"] = np.maximum(0.0, np.array([e[2] for e in edges_w]) - total_pair)
    return True, (s, I_pair, wr, sub_caps)


def verify_subnetwork_entropies_4(n, edges_w, s, I_pair, wr, sub_caps, tol=1e-6):
    for e_idx, (_, _, cap) in enumerate(edges_w):
        tot = sum(sub_caps[pr][e_idx] for pr in PAIRS_4) + sub_caps["r"][e_idx]
        assert abs(tot - cap) < tol
        assert sub_caps["r"][e_idx] >= -tol
        for pr in PAIRS_4:
            assert sub_caps[pr][e_idx] >= -tol

    for pr in PAIRS_4:
        ew_ij = [(u, v, float(sub_caps[pr][idx])) for idx, (u, v, _) in enumerate(edges_w)]
        s_ij, _, I3_ij, _ = exact_entropies_4(n, ew_ij)
        w_ij = 0.5 * I_pair[pr]
        for t in range(4):
            assert abs(s_ij[str(t)] - (w_ij if t in pr else 0.0)) < tol
        for kname in ["01", "02", "03"]:
            tset = {int(kname[0]), int(kname[1])}
            assert abs(s_ij[kname] - (w_ij if len(tset & set(pr)) == 1 else 0.0)) < tol
        assert abs(I3_ij) < tol

    ew_r = [(u, v, float(sub_caps["r"][idx])) for idx, (u, v, _) in enumerate(edges_w)]
    s_r, I_r, I3_r, _ = exact_entropies_4(n, ew_r)
    for t in range(4):
        assert abs(s_r[str(t)] - wr) < tol
    for kname in ["01", "02", "03"]:
        assert abs(s_r[kname] - 2.0 * wr) < tol
    for pr in PAIRS_4:
        assert abs(I_r[pr]) < tol
    assert abs((-0.5 * I3_r) - wr) < tol


def suite_1_n4_constructive():
    print("=== SUITE 1: Direct n=4 Proof Execution (Asymmetric K_4 Multiflow + L_{ij} Peeling) ===", flush=True)
    t0 = time.time()
    random.seed(20261221)
    steps = graphs_checked = 0
    test_cases = []
    for _ in range(25):
        ew = [(u, v, float(random.choice([1, 2, 3]))) for u, v in G9_EDGES]
        for _ in range(random.randint(1, 3)):
            u, v = sorted(random.sample(range(9), 2))
            ew.append((u, v, float(random.choice([1, 2]))))
        agg = {}
        for u, v, w in ew:
            agg[(u, v)] = agg.get((u, v), 0.0) + w
        test_cases.append((9, [(u, v, w) for (u, v), w in agg.items()]))
    for _ in range(75):
        n = random.choice([6, 7, 8, 9])
        p = random.uniform(0.4, 0.85)
        ew = [(u, v, float(random.choice([1, 2, 3]))) for u in range(n) for v in range(u + 1, n) if random.random() < p]
        if len(ew) >= n:
            test_cases.append((n, ew))

    for n, ew in test_cases:
        s0, I0, I30, _ = exact_entropies_4(n, ew)
        wr0 = -0.5 * I30
        cur = list(ew)
        full = (1 << n) - 1
        sub_caps = {pr: np.zeros(len(ew)) for pr in PAIRS_4}

        for pair in PAIRS_4:
            p0, p1 = pair
            q0, q1 = [x for x in range(4) if x not in pair]
            k_p0p1, k_p0q0, k_p0q1 = pair_cut_key(p0, p1), pair_cut_key(p0, q0), pair_cut_key(p0, q1)
            for _ in range(100):
                s, _, _, mcuts = exact_entropies_4(n, cur)
                w_target = 0.5 * (s[str(p0)] + s[str(p1)] - s[k_p0p1])
                if w_target <= 1e-8:
                    break
                f_signed = solve_asymmetric_k4_multiflow(n, cur, pair)
                paths = conformal_path_decomposition(cur, f_signed, p0, p1)

                def orient_with(mask, keep):
                    return mask if ((mask >> keep) & 1) else (full ^ mask)

                L_mask = full
                for mc in mcuts[k_p0p1]:
                    L_mask &= orient_with(mc, p0)
                for mc in mcuts[str(q0)]:
                    assert (L_mask & orient_with(mc, q0)) == 0
                for mc in mcuts[str(q1)]:
                    assert (L_mask & orient_with(mc, q1)) == 0

                in_paths = [(wt, vp, ep) for wt, vp, ep in paths if all((L_mask >> v) & 1 for v in vp)]
                assert sum(wt for wt, _, _ in in_paths) >= w_target - 1e-7
                _, vp_star, ep_star = in_paths[0]
                assert q0 not in vp_star and q1 not in vp_star
                for key in [str(q0), str(q1), k_p0p1]:
                    for mc in mcuts[key]:
                        assert sum(1 for ei in ep_star if ((mc >> cur[ei][0]) & 1) != ((mc >> cur[ei][1]) & 1)) == 0
                for key in [str(p0), str(p1), k_p0q0, k_p0q1]:
                    for mc in mcuts[key]:
                        assert sum(1 for ei in ep_star if ((mc >> cur[ei][0]) & 1) != ((mc >> cur[ei][1]) & 1)) == 1

                ep_set = set(ep_star)
                eps = min(w_target, min(cur[ei][2] for ei in ep_star))
                u_arr = np.array([e[0] for e in cur], dtype=np.int32)
                v_arr = np.array([e[1] for e in cur], dtype=np.int32)
                w_arr = np.array([e[2] for e in cur], dtype=np.float64)
                p_arr = np.array([1.0 if i in ep_set else 0.0 for i in range(len(cur))], dtype=np.float64)
                masks = (np.arange(1 << (n - 1), dtype=np.int32) << 1) | 1
                tpat = masks & 15
                valid = np.where(tpat != 15)[0]
                vm, vt = masks[valid], tpat[valid]
                cross = (((vm[:, None] >> u_arr[None, :]) & 1) ^ ((vm[:, None] >> v_arr[None, :]) & 1)).astype(np.float64)
                cvals, kvals = cross @ w_arr, cross @ p_arr
                for pat, kname in [(1, "0"), (13, "1"), (11, "2"), (7, "3"), (3, "01"), (5, "02"), (9, "03")]:
                    idx = np.where(vt == pat)[0]
                    d_u = 1.0 if (((pat >> p0) & 1) != ((pat >> p1) & 1)) else 0.0
                    excess = kvals[idx] - d_u
                    pos = np.where(excess > 1e-9)[0]
                    if len(pos) > 0:
                        eps = min(eps, float(np.min((cvals[idx[pos]] - s[kname]) / excess[pos])))
                assert eps > 1e-9
                for ei in ep_star:
                    sub_caps[pair][ei] += eps
                cur = [(u, v, (cap - eps if i in ep_set else cap)) for i, (u, v, cap) in enumerate(cur)]
                steps += 1

        sub_caps["r"] = np.array([cap for _, _, cap in cur])
        verify_subnetwork_entropies_4(n, ew, s0, I0, wr0, sub_caps)
        graphs_checked += 1
    print(f"  PASS: {graphs_checked} graphs, {steps} constructive peeling steps ({time.time()-t0:.1f}s).", flush=True)


def suite_2_n4_compact_lp():
    print("\n=== SUITE 2: Compact O(|E|)-Variable LP (Atlas n=5,6 + Famous + Boundary Subsets) ===", flush=True)
    t0 = time.time()
    checked = 0
    for G in [G for G in nx.graph_atlas_g() if G.number_of_nodes() in (5, 6) and nx.is_connected(G)]:
        n = G.number_of_nodes()
        ew = [(min(u, v), max(u, v), 1.0) for u, v in G.edges()]
        ok, data = solve_compact_polynomial_lp(n, ew)
        assert ok
        verify_subnetwork_entropies_4(n, ew, *data)
        checked += 1
    famous = [
        ("K5", 5, [(u, v, 1.0) for u in range(5) for v in range(u + 1, 5)]),
        ("K6", 6, [(u, v, 1.0) for u in range(6) for v in range(u + 1, 6)]),
        ("K33", 6, [(u, v, 1.0) for u in [0, 1, 4] for v in [2, 3, 5]]),
        ("Octahedron", 6, [(min(u, v), max(u, v), 1.0) for u, v in nx.octahedral_graph().edges()]),
        ("Cube", 8, [(min(u, v), max(u, v), 1.0) for u, v in nx.cubical_graph().edges()]),
        ("K44", 8, [(u, v, 1.0) for u in [0, 1, 4, 5] for v in [2, 3, 6, 7]]),
        ("G9", 9, [(u, v, 1.0) for u, v in G9_EDGES]),
        ("Petersen", 10, [(min(u, v), max(u, v), 1.0) for u, v in nx.petersen_graph().edges()]),
    ]
    for name, n, ew in famous:
        ok, data = solve_compact_polynomial_lp(n, ew)
        assert ok, f"Compact LP failed on {name}"
        verify_subnetwork_entropies_4(n, ew, *data)
        checked += 1
    random.seed(12345)
    for _ in range(20):
        raw = [(u, v, float(random.choice([1, 2, 3]))) for u in range(12) for v in range(u + 1, 12) if random.random() < 0.45]
        cmap = {0: 0, 1: 0, 2: 1, 3: 1, 4: 2, 5: 2, 6: 3, 7: 3, 8: 4, 9: 5, 10: 6, 11: 7}
        agg = {}
        for u, v, w in raw:
            cu, cv = cmap[u], cmap[v]
            if cu != cv:
                key = (min(cu, cv), max(cu, cv))
                agg[key] = agg.get(key, 0.0) + w
        ew_c = [(u, v, w) for (u, v), w in agg.items()]
        ok, data = solve_compact_polynomial_lp(8, ew_c)
        assert ok
        verify_subnetwork_entropies_4(8, ew_c, *data)
        checked += 1
    print(f"  PASS: {checked} networks (133 Atlas + 8 famous + 20 subset contractions) ({time.time()-t0:.1f}s).", flush=True)


def suite_3_n4_half_integrality():
    print("\n=== SUITE 3: Empirical Half-Integrality Census (n=4 Integer Networks) ===", flush=True)
    t0 = time.time()
    random.seed(2026)
    mixed = half_ok = 0
    for tr in range(220):
        if tr < 70:
            n = 9
            ew = [(u, v, float(random.choice([1, 2, 3]))) for u, v in G9_EDGES]
            for _ in range(random.randint(1, 3)):
                u, v = sorted(random.sample(range(9), 2))
                ew.append((u, v, float(random.choice([1, 2]))))
            agg = {}
            for u, v, w in ew:
                agg[(u, v)] = agg.get((u, v), 0.0) + w
            ew = [(u, v, w) for (u, v), w in agg.items()]
        else:
            n = random.choice([6, 7, 8, 9, 10])
            ew = [(u, v, float(random.choice([1, 2, 3]))) for u in range(n) for v in range(u + 1, n) if random.random() < 0.5]
            if len(ew) < n:
                continue
        _, I_pair, I3, _ = exact_entropies_4(n, ew)
        if (-0.5 * I3) <= 1e-8 or not any(v > 1e-8 for v in I_pair.values()):
            continue
        mixed += 1
        ok2, _ = solve_compact_polynomial_lp(n, ew, scale=2, integer_pairwise=True)
        if ok2:
            half_ok += 1
    assert half_ok == mixed
    print(f"  PASS: {half_ok}/{mixed} strictly mixed integer networks admitted a half-integral decomposition ({time.time()-t0:.1f}s).", flush=True)


def suite_4_G9_spider_obstruction():
    print("\n=== SUITE 4: Exact Rational Verification of G_9 Spider-Packing Gap (2 and 8/3 vs 3) ===", flush=True)
    mins = {"0": 999, "1": 999, "2": 999, "3": 999, "01": 999, "02": 999, "03": 999}
    pat_map = {1: "0", 13: "1", 11: "2", 7: "3", 3: "01", 5: "02", 9: "03"}
    for k in range(256):
        mask = (k << 1) | 1
        pat = mask & 15
        if pat == 15:
            continue
        cap = sum(1 for u, v in G9_EDGES if ((mask >> u) & 1) != ((mask >> v) & 1))
        if cap < mins[pat_map[pat]]:
            mins[pat_map[pat]] = cap
    assert mins == {"0": 3, "1": 3, "2": 3, "3": 3, "01": 6, "02": 6, "03": 6}
    wr = Fraction(3, 1)

    side0 = {0, 1, 2, 3, 8}
    assert all((u in side0) != (v in side0) for u, v in G9_EDGES)
    G = nx.Graph(G9_EDGES)
    for c in range(4, 9):
        assert sum(nx.shortest_path_length(G, c, t) for t in range(4)) >= 6
    assert Fraction(len(G9_EDGES), 6) == Fraction(8, 3) < wr

    opp = {4: 3, 5: 2, 6: 1, 7: 0}
    adj = {4: [0, 1, 2], 5: [0, 1, 3], 6: [0, 2, 3], 7: [1, 2, 3]}
    used_disjoint = {e: Fraction(0) for e in G9_EDGES}
    tot_disj = Fraction(0)
    for c in [4, 5, 6, 7]:
        for u in [4, 5, 6, 7]:
            if u == c:
                continue
            legs = [[c, a] for a in adj[c]] + [[c, 8, u, opp[c]]]
            assert {p[-1] for p in legs} == {0, 1, 2, 3}
            sp_edges = [(min(p[i], p[i + 1]), max(p[i], p[i + 1])) for p in legs for i in range(len(p) - 1)]
            assert len(sp_edges) == len(set(sp_edges))
            for e in sp_edges:
                used_disjoint[e] += Fraction(1, 6)
            tot_disj += Fraction(1, 6)
    assert tot_disj == Fraction(2, 1)
    assert all(val <= Fraction(1, 1) for val in used_disjoint.values())
    assert all(used_disjoint[(v, 8)] == Fraction(1, 1) for v in [4, 5, 6, 7])

    used = {e: Fraction(0) for e in G9_EDGES}
    tot_walk = Fraction(0)
    for c in [4, 5, 6, 7]:
        leg_sum = {t: Fraction(0) for t in range(4)}
        for a in adj[c]:
            used[(min(c, a), max(c, a))] += Fraction(2, 3)
            leg_sum[a] += Fraction(2, 3)
        t_far = opp[c]
        for u in [4, 5, 6, 7]:
            if u != c:
                for x, y in [(c, 8), (8, u), (u, t_far)]:
                    used[(min(x, y), max(x, y))] += Fraction(1, 6)
                leg_sum[t_far] += Fraction(1, 6)
        for a in adj[c]:
            for u in [4, 5, 6, 7]:
                if u != c and a in adj[u]:
                    for x, y in [(c, a), (a, u), (u, t_far)]:
                        used[(min(x, y), max(x, y))] += Fraction(1, 36)
                    leg_sum[t_far] += Fraction(1, 36)
        assert all(val == Fraction(2, 3) for val in leg_sum.values())
        tot_walk += Fraction(2, 3)
    assert tot_walk == Fraction(8, 3) and all(val == Fraction(1, 1) for val in used.values())

    # Cross-check against exact center-routed 4-walk LP
    m = len(G9_EDGES)
    n_flow = 5 * 4 * 2 * m
    num_vars = n_flow + 5
    c_obj = np.zeros(num_vars)
    c_obj[n_flow:] = -1.0
    eq_rows = []
    for ci, center in enumerate(range(4, 9)):
        for t in range(4):
            off = (ci * 4 + t) * 2 * m
            for v in range(9):
                if v == t:
                    continue
                r = []
                for e, (u, w) in enumerate(G9_EDGES):
                    if u == v:
                        r.extend([(off + 2 * e, 1.0), (off + 2 * e + 1, -1.0)])
                    elif w == v:
                        r.extend([(off + 2 * e, -1.0), (off + 2 * e + 1, 1.0)])
                if v == center:
                    r.append((n_flow + ci, -1.0))
                eq_rows.append(r)
    A_eq = lil_matrix((len(eq_rows), num_vars))
    for ri, r in enumerate(eq_rows):
        for col, val in r:
            A_eq[ri, col] += val
    A_ub = lil_matrix((m, num_vars))
    for e in range(m):
        for ci in range(5):
            for t in range(4):
                off = (ci * 4 + t) * 2 * m
                A_ub[e, off + 2 * e] = 1.0
                A_ub[e, off + 2 * e + 1] = 1.0
    res = linprog(c_obj, A_ub=A_ub.tocsc(), b_ub=np.ones(m), A_eq=A_eq.tocsc(), b_eq=np.zeros(len(eq_rows)), bounds=(0.0, None), method="highs")
    assert res.success and abs(-res.fun - 8.0 / 3.0) < 1e-9
    print("  PASS: G_9 exact cuts, edge-disjoint 4-spider opt = 2 < 3, center-routed 4-walk opt = 8/3 < 3.", flush=True)


def cut_key_5(m):
    m &= 31
    if m == 0 or m == 31:
        return None
    return m if (m & 1) else (31 ^ m)


def build_20_rays_C5():
    rays, names = [], []
    for i, j in itertools.combinations(range(5), 2):
        rays.append([1 if (((m >> i) & 1) != ((m >> j) & 1)) else 0 for m in CUTS_5])
        names.append(f"Bell({i},{j})")
    for k in range(5):
        rays.append([min(cnt := sum(((m >> t) & 1) for t in range(5) if t != k), 4 - cnt) for m in CUTS_5])
        names.append(f"PT4(-{k})")
    for h in range(5):
        rays.append([min(w := sum((2 if t == h else 1) for t in range(5) if ((m >> t) & 1)), 6 - w) for m in CUTS_5])
        names.append(f"Star2({h})")
    return np.array(rays, dtype=np.int64).T, names


def exact_cut_lp_C5(n, edges_w):
    m = len(edges_w)
    cuts_by_type = [[] for _ in range(15)]
    S = np.full(15, np.inf)
    for k in range(1 << (n - 1)):
        mask = (k << 1) | 1
        tpat = mask & 31
        if tpat == 31:
            continue
        ci = CUT_IDX_5[tpat]
        crossed = [ei for ei, (u, v, _) in enumerate(edges_w) if ((mask >> u) & 1) != ((mask >> v) & 1)]
        cap = sum(edges_w[ei][2] for ei in crossed)
        if cap < S[ci]:
            S[ci] = cap
        cuts_by_type[ci].append(crossed)

    R, names = build_20_rays_C5()
    nr = 20
    idx_t = nr + nr * m
    num_vars = idx_t + 1
    c_obj = np.zeros(num_vars)
    c_obj[idx_t] = 1.0

    A_eq = lil_matrix((15, num_vars))
    for ci in range(15):
        for r in range(nr):
            if R[ci, r] != 0:
                A_eq[ci, r] = float(R[ci, r])

    rows, rhs = [], []
    for ei, (_, _, cap) in enumerate(edges_w):
        rows.append([(nr + r * m + ei, 1.0) for r in range(nr)] + [(idx_t, -cap)])
        rhs.append(cap)
    for r in range(nr):
        for ci in range(15):
            req = int(R[ci, r])
            if req <= 0:
                continue
            for crossed in cuts_by_type[ci]:
                rows.append([(r, float(req))] + [(nr + r * m + ei, -1.0) for ei in crossed])
                rhs.append(0.0)

    A_ub = lil_matrix((len(rows), num_vars))
    for ri, row in enumerate(rows):
        for col, val in row:
            A_ub[ri, col] += val
    res = linprog(c_obj, A_ub=A_ub.tocsc(), b_ub=np.array(rhs), A_eq=A_eq.tocsc(), b_eq=S, bounds=(0.0, None), method="highs")
    assert res.success, res.message
    return float(res.x[idx_t]), S, res.x[:nr], names


def suite_5_H9_exact_rational():
    print("\n=== SUITE 5: Exact Rational Verification of H_9(d) (Theorem 4) ===", flush=True)
    G = nx.Graph(H9_EDGES)
    is_planar, _ = nx.check_planarity(G)
    assert G.number_of_nodes() == 9 and G.number_of_edges() == 13 and is_planar and nx.is_bipartite(G)

    R20, names20 = build_20_rays_C5()
    r1 = [int(x) for x in R20[:, 13]]
    r2 = [int(x) for x in R20[:, 19]]

    for d in [Fraction(1, 1), Fraction(7, 6), Fraction(4, 3), Fraction(2, 1)]:
        caps = [Fraction(1)] * 9 + [d] * 3 + [Fraction(1)]
        S = [Fraction(999)] * 15
        for k in range(256):
            mask = (k << 1) | 1
            tpat = mask & 31
            if tpat == 31:
                continue
            ci = CUT_IDX_5[tpat]
            val = sum(caps[ei] for ei, (u, v) in enumerate(H9_EDGES) if ((mask >> u) & 1) != ((mask >> v) & 1))
            if val < S[ci]:
                S[ci] = val
        assert all(S[ci] == r1[ci] + r2[ci] for ci in range(15))

    def mmi_val(vec, a, b, c):
        d_pair = 31 ^ ((1 << a) | (1 << b) | (1 << c))
        return (int(vec[CUT_IDX_5[cut_key_5((1 << a) | (1 << b))]])
                + int(vec[CUT_IDX_5[cut_key_5((1 << a) | (1 << c))]])
                + int(vec[CUT_IDX_5[cut_key_5((1 << b) | (1 << c))]])
                - int(vec[CUT_IDX_5[cut_key_5(1 << a)]])
                - int(vec[CUT_IDX_5[cut_key_5(1 << b)]])
                - int(vec[CUT_IDX_5[cut_key_5(1 << c)]])
                - int(vec[CUT_IDX_5[cut_key_5(d_pair)]]))

    survivors = []
    for r in range(20):
        vec = R20[:, r]
        mi_sum = sum(int(vec[CUT_IDX_5[cut_key_5(1 << i)]]) + int(vec[CUT_IDX_5[cut_key_5(1 << j)]])
                     - int(vec[CUT_IDX_5[cut_key_5((1 << i) | (1 << j))]])
                     for i, j in itertools.combinations(range(5), 2))
        if mi_sum == 0 and mmi_val(vec, 0, 1, 3) == 0 and mmi_val(vec, 0, 2, 3) == 0 and mmi_val(vec, 1, 2, 3) == 0:
            survivors.append(names20[r])
    assert survivors == ["PT4(-3)", "Star2(4)"]

    U_cuts = [{0, 1, 5}, {0, 2, 6}, {1, 2, 7}]
    W_cuts = [{0, 4, 5, 6}, {1, 4, 5, 7}, {2, 4, 6, 7}]
    assert [sum(1 for U in U_cuts if (u in U) != (v in U)) for u, v in H9_EDGES] == [1]*12 + [0]
    assert [sum(1 for W in W_cuts if (u in W) != (v in W)) for u, v in H9_EDGES] == [1]*9 + [2]*3 + [0]

    c1 = [Fraction(1, 2)] * 6 + [Fraction(1, 3)] * 3 + [Fraction(2, 3)] * 3 + [Fraction(0)]
    c2 = [Fraction(1, 2)] * 6 + [Fraction(2, 3)] * 3 + [Fraction(2, 3)] * 3 + [Fraction(1)]
    s1, s2 = [Fraction(999)] * 15, [Fraction(999)] * 15
    for k in range(256):
        mask = (k << 1) | 1
        tpat = mask & 31
        if tpat == 31:
            continue
        ci = CUT_IDX_5[tpat]
        v1 = sum(c1[ei] for ei, (u, v) in enumerate(H9_EDGES) if ((mask >> u) & 1) != ((mask >> v) & 1))
        v2 = sum(c2[ei] for ei, (u, v) in enumerate(H9_EDGES) if ((mask >> u) & 1) != ((mask >> v) & 1))
        if v1 < s1[ci]: s1[ci] = v1
        if v2 < s2[ci]: s2[ci] = v2
    assert s1 == [Fraction(x) for x in r1] and s2 == [Fraction(x) for x in r2]
    print("  PASS: H_9(d) planar, bipartite, 255-cut entropies, 2-ray uniqueness, U/W cut covers, sharp d=4/3.", flush=True)


def suite_6_H9_lp_minimality_subdivision():
    print("\n=== SUITE 6: Exact Cut-LP Phase Transition, Edge-Minimality, Subdivision, and Related Graphs ===", flush=True)
    t1, _, _, _ = exact_cut_lp_C5(9, [(u, v, 1.0) for u, v in H9_EDGES])
    assert abs(t1 - 1.0 / 12.0) < 1e-9
    t43, _, _, _ = exact_cut_lp_C5(9, [(u, v, 4.0 / 3.0 if i in (9, 10, 11) else 1.0) for i, (u, v) in enumerate(H9_EDGES)])
    assert t43 < 1e-9
    for drop_i in range(13):
        tv, _, _, _ = exact_cut_lp_C5(9, [(u, v, 1.0) for i, (u, v) in enumerate(H9_EDGES) if i != drop_i])
        assert tv < 1e-9
    sub_edges = [(u, v, 1.0) for (u, v) in H9_EDGES if (u, v) != (8, 5)] + [(8, 9, 1.0), (9, 5, 1.0)]
    t_sub, _, _, _ = exact_cut_lp_C5(10, sub_edges)
    assert abs(t_sub - 1.0 / 12.0) < 1e-9
    t_g95, _, _, _ = exact_cut_lp_C5(9, [(u, v, 1.0) for u, v in G9_5_EDGES])
    assert abs(t_g95 - 1.0 / 18.0) < 1e-9
    t_g10, _, _, _ = exact_cut_lp_C5(10, [(u, v, 1.0) for u, v in G10_EDGES])
    assert abs(t_g10 - 1.0 / 39.0) < 1e-9
    print("  PASS: t*(H_9)=1/12, t*(H_9(4/3))=0, 13/13 deletions decompose, subdivision t*=1/12, G_9^(5)=1/18, G_10=1/39.", flush=True)


def suite_7_atlas_n5_minimality():
    print("\n=== SUITE 7: Connected Atlas n=6 (112 graphs) and n=7 (853 graphs) at 5 Terminals ===", flush=True)
    t0 = time.time()
    count = 0
    for nv in [6, 7]:
        for G in [G for G in nx.graph_atlas_g() if G.number_of_nodes() == nv and nx.is_connected(G)]:
            tv, _, _, _ = exact_cut_lp_C5(nv, [(min(u, v), max(u, v), 1.0) for u, v in G.edges()])
            assert tv < 1e-8
            count += 1
    print(f"  PASS: All {count} connected Atlas graphs on 6 and 7 vertices decompose with t*=0 ({time.time()-t0:.1f}s).", flush=True)


def suite_8_connected_lift():
    print("\n=== SUITE 8: Connected Planar Bipartite Lift H_{n+4} (and Independent-Boundary Subdivision) ===", flush=True)
    for n_terms in [6, 7]:
        shift = n_terms - 5
        def rmap(v):
            return v if v < 5 else v + shift
        edges = [(rmap(u), rmap(v)) for u, v in H9_EDGES] + [(3, k) for k in range(5, n_terms)]
        nv = n_terms + 4
        G = nx.Graph(edges)
        is_planar, _ = nx.check_planarity(G)
        assert G.number_of_nodes() == nv and G.number_of_edges() == n_terms + 8
        assert nx.is_connected(G) and is_planar and nx.is_bipartite(G)

        rng = np.random.default_rng(2026 + n_terms)
        caps = rng.uniform(0.1, 3.0, size=len(edges))
        caps_prime = caps.copy()
        bridge_w = {}
        for idx, (u, v) in enumerate(edges):
            if u == 3 and 5 <= v < n_terms:
                bridge_w[v] = caps[idx]
                caps_prime[idx] = 0.0

        full_t = (1 << n_terms) - 1
        u_arr = np.array([e[0] for e in edges], dtype=np.int32)
        v_arr = np.array([e[1] for e in edges], dtype=np.int32)
        masks = (np.arange(1 << (nv - 1), dtype=np.int32) << 1) | 1
        tpat = masks & full_t
        valid = np.where(tpat != full_t)[0]
        vm, vt = masks[valid], tpat[valid]
        cross = (((vm[:, None] >> u_arr[None, :]) & 1) ^ ((vm[:, None] >> v_arr[None, :]) & 1)).astype(np.float64)
        val_full, val_prime = cross @ caps, cross @ caps_prime
        for pat in range(1, full_t, 2):
            idx = np.where(vt == pat)[0]
            bell_sum = sum(w for k, w in bridge_w.items() if (((pat >> 3) & 1) != ((pat >> k) & 1)))
            assert abs(float(np.min(val_full[idx])) - (float(np.min(val_prime[idx])) + bell_sum)) < 1e-9

        # Also check independent-boundary subdivision (subdivide each (3, k) with a bulk vertex)
        sub_edges = [(rmap(u), rmap(v)) for u, v in H9_EDGES]
        next_v = nv
        for k in range(5, n_terms):
            sub_edges.extend([(3, next_v), (next_v, k)])
            next_v += 1
        Gsub = nx.Graph(sub_edges)
        ip, _ = nx.check_planarity(Gsub)
        assert nx.is_connected(Gsub) and ip and nx.is_bipartite(Gsub)
        assert all(not (u < n_terms and v < n_terms) for u, v in Gsub.edges())
    print("  PASS: H_{n+4} (n=6,7) connected, planar, bipartite, exact Bell split, and independent-boundary subdivision verified.", flush=True)


if __name__ == "__main__":
    suite_1_n4_constructive()
    suite_2_n4_compact_lp()
    suite_3_n4_half_integrality()
    suite_4_G9_spider_obstruction()
    suite_5_H9_exact_rational()
    suite_6_H9_lp_minimality_subdivision()
    suite_7_atlas_n5_minimality()
    suite_8_connected_lift()
    print("\nALL 8 UNIFIED VERIFICATION SUITES PASSED 100%!")
