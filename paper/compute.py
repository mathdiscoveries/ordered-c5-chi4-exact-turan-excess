"""Hermetic diagnostic verification for ordered-c5-chi4-exact-turan-excess."""

# Standard Library
import itertools
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

# First Party
from ouropen_emit import Emitter

H1 = ((1, 2), (1, 3), (2, 4), (3, 5), (4, 5))
H2 = ((1, 2), (1, 3), (2, 5), (3, 4), (4, 5))
H2_REV = ((1, 2), (1, 4), (2, 3), (3, 5), (4, 5))

CONSTRUCTIONS_N_MAX = 18
SATURATION_N_MAX = 10
EXHAUSTIVE_N_MAX = 6
TABLE_N_MAX = 12


def require(cond, msg):
    """Fail loudly even under python -O."""
    if not cond:
        raise RuntimeError(msg)


def audit_sanity_declarations():
    """Classify every theorem in OrderedC5/Sanity.lean by explicit role."""
    here = pathlib.Path(__file__).resolve().parent
    cands = (
        here / 'lean' / 'OrderedC5' / 'Sanity.lean',
        here.parents[2] / 'findings' / 'ordered-c5-chi4-exact-turan-excess' / 'lean' / 'OrderedC5' / 'Sanity.lean',
    )
    sanity_path = next((p for p in cands if p.is_file()), None)
    require(sanity_path is not None, 'OrderedC5/Sanity.lean not found')
    text = sanity_path.read_text(encoding='utf-8')
    decls = re.findall(r'(?m)^theorem\s+([A-Za-z0-9_]+)\b', text)
    expected_yes = {
        'graph_yes', 'edgeCount_yes', 'contains_yes', 'turan_yes',
        'colorable_yes', 'chromatic_yes', 'fiveCycle_yes', 'ofEdges_yes',
        'deleteEdge_yes', 'one_yes', 'two_yes', 'two_rev_yes',
        'reverse_yes', 'split_yes', 'pathRel_yes', 'starRel_yes',
        'pathGraph_yes', 'starGraph_yes', 'isK4_yes',
    }
    expected_no = {
        'graph_no', 'edgeCount_no', 'contains_no', 'turan_no',
        'colorable_no', 'chromatic_no', 'fiveCycle_no', 'ofEdges_no',
        'deleteEdge_no', 'one_no', 'two_no', 'two_rev_no',
        'reverse_no', 'split_no', 'pathRel_no', 'starRel_no',
        'pathGraph_no', 'starGraph_no', 'isK4_no',
    }
    expected_wit = {
        'interval_chromatic_four_iff_nonvacuous',
        'interval_color_critical_nonvacuous',
        'ordered_turan_number_nonvacuous',
        'turan_reverse_nonvacuous',
        'deletion_triangle_one_nonvacuous',
        'deletion_triangle_two_nonvacuous',
        'upper_bound_nonvacuous',
    }
    expected_helpers = {
        'patterns_are_five_cycles_nonvacuous',
        'excess_formula_nonvacuous',
        'path_construction_nonvacuous',
        'star_construction_nonvacuous',
        'critical_one_nonvacuous',
        'critical_two_nonvacuous',
        'critical_two_rev_nonvacuous',
        'pattern_reversals_nonvacuous',
        'reversed_star_construction_nonvacuous',
        'chromatic_one',
        'plainCycle_cycle',
        'plainCycle_not_pattern',
        'interval_chromatic_four_iff_both_sides',
    }
    decl_set = set(decls)
    require(len(decls) == len(decl_set), 'Duplicate theorem names in Sanity.lean')
    yes_found = decl_set & expected_yes
    no_found = decl_set & expected_no
    wit_found = decl_set & expected_wit
    hlp_found = decl_set & expected_helpers
    require(yes_found == expected_yes, f'Missing _yes tests: {expected_yes - yes_found}')
    require(no_found == expected_no, f'Missing _no tests: {expected_no - no_found}')
    require(wit_found == expected_wit, f'Missing witnesses: {expected_wit - wit_found}')
    require(hlp_found == expected_helpers, f'Missing helpers: {expected_helpers - hlp_found}')
    classified = yes_found | no_found | wit_found | hlp_found
    require(decl_set == classified, f'Unclassified Sanity.lean decls: {decl_set - classified}')
    return len(yes_found), len(no_found), len(wit_found), len(hlp_found), len(decls)


def f_bound(n):
    """Exact ordered Turan number floor((n^2 + n - 1) / 3) for n >= 1."""
    return (n * n + n - 1) // 3


def t3(n):
    """Balanced 3-partite Turan number floor(n^2 / 3)."""
    return (n * n) // 3


def rev_graph(k, edges):
    """Order-reversal of an ordered graph on [k]."""
    out = []
    for u, v in edges:
        a, b = k + 1 - v, k + 1 - u
        out.append((a, b) if a < b else (b, a))
    return tuple(sorted(out))


def interval_chi(k, edges):
    """Exact interval chromatic number of an ordered graph on [k]."""
    best = k
    for mask in range(1 << (k - 1)):
        col = [0] * (k + 1)
        c = 0
        for v in range(1, k + 1):
            col[v] = c
            if v < k and (mask & (1 << (v - 1))):
                c += 1
        if all(col[u] != col[v] for u, v in edges):
            if c + 1 < best:
                best = c + 1
    return best


def contains_ordered(n, edge_set, pattern):
    """Return True iff ordered graph ([n], edge_set) contains pattern."""
    for vs in itertools.combinations(range(1, n + 1), 5):
        ok = True
        for a, b in pattern:
            if (vs[a - 1], vs[b - 1]) not in edge_set:
                ok = False
                break
        if ok:
            return True
    return False


def build_g1(n):
    """Middle-path construction G_1(n) avoiding H_1."""
    a = n // 3
    b = (n + 2) // 3
    i1 = range(1, a + 1)
    i2 = range(a + 1, a + b + 1)
    i3 = range(a + b + 1, n + 1)
    edges = set()
    for p, q in ((i1, i2), (i1, i3), (i2, i3)):
        for u in p:
            for v in q:
                edges.add((u, v))
    for i in range(a + 1, a + b):
        edges.add((i, i + 1))
    return edges


def build_g2(n):
    """Middle-star construction G_2(n) avoiding H_2."""
    a = n // 3
    b = (n + 2) // 3
    i1 = range(1, a + 1)
    i2 = range(a + 1, a + b + 1)
    i3 = range(a + b + 1, n + 1)
    edges = set()
    for p, q in ((i1, i2), (i1, i3), (i2, i3)):
        for u in p:
            for v in q:
                edges.add((u, v))
    m2 = a + 1
    for j in range(a + 2, a + b + 1):
        edges.add((m2, j))
    return edges


def exhaustive_max_and_count(n, pattern):
    """Exhaustively check all 2^C(n,2) ordered graphs on [n]."""
    pairs = [(i, j) for i in range(1, n + 1) for j in range(i + 1, n + 1)]
    pidx = {e: k for k, e in enumerate(pairs)}
    pat_masks = []
    for vs in itertools.combinations(range(1, n + 1), 5):
        m = 0
        for a, b in pattern:
            m |= 1 << pidx[(vs[a - 1], vs[b - 1])]
        pat_masks.append(m)
    m_edges = len(pairs)
    best = -1
    count = 0
    for g in range(1 << m_edges):
        cnt = g.bit_count()
        if cnt < best:
            continue
        has_pat = False
        for pm in pat_masks:
            if (g & pm) == pm:
                has_pat = True
                break
        if has_pat:
            continue
        if cnt > best:
            best = cnt
            count = 1
        elif cnt == best:
            count += 1
    return best, count, 1 << m_edges


def main():
    em = Emitter()
    em.emit(
        'constructions_n_max',
        CONSTRUCTIONS_N_MAX,
        note='input_param: Upper n verified for G_1(n), G_2(n), and G_2(n)^rev avoidance',
    )
    em.emit(
        'saturation_n_max',
        SATURATION_N_MAX,
        note='input_param: Upper n checked for edge-maximality (saturation) of constructions',
    )
    em.emit(
        'exhaustive_n_max',
        EXHAUSTIVE_N_MAX,
        note='input_param: Upper n for exhaustive enumeration of all simple ordered graphs',
    )
    em.emit(
        'table_n_max',
        TABLE_N_MAX,
        note='input_param: Upper n tabulated in the exact Turan values table',
    )

    # 1. Classify all labeled ordered 5-cycles on [5]
    cycles = set()
    for perm in itertools.permutations([2, 3, 4, 5]):
        seq = (1,) + perm
        es = []
        for i in range(5):
            u, v = seq[i], seq[(i + 1) % 5]
            es.append((u, v) if u < v else (v, u))
        cycles.add(tuple(sorted(es)))
    by_chi = {3: [], 4: [], 5: []}
    for cyc in sorted(cycles):
        by_chi[interval_chi(5, cyc)].append(cyc)

    em.check('total_c5_count_12', len(cycles) == 12)
    em.check('chi3_count_8', len(by_chi[3]) == 8)
    em.check('chi4_count_3', len(by_chi[4]) == 3)
    em.check('chi5_count_1', len(by_chi[5]) == 1)
    em.check('chi4_exact_set', set(by_chi[4]) == {H1, H2, H2_REV})
    em.check('h1_self_reverse', rev_graph(5, H1) == H1)
    em.check('h2_reversal_pair', rev_graph(5, H2) == H2_REV)
    em.check(
        'critical_h1',
        interval_chi(5, tuple(e for e in H1 if e != (1, 2))) == 3,
    )
    em.check(
        'critical_h2',
        interval_chi(5, tuple(e for e in H2 if e != (3, 4))) == 3,
    )
    em.check(
        'critical_h2rev',
        interval_chi(5, tuple(e for e in H2_REV if e != (2, 3))) == 3,
    )

    em.emit('total_ordered_c5', len(cycles), note='Total labeled ordered 5-cycles on [5]')
    em.emit('chi3_c5_count', len(by_chi[3]), note='Labeled ordered 5-cycles with chi_< = 3')
    em.emit('chi4_c5_count', len(by_chi[4]), note='Labeled ordered 5-cycles with chi_< = 4')
    em.emit('chi5_c5_count', len(by_chi[5]), note='Labeled ordered 5-cycles with chi_< = 5')

    # 2. Exhaustive 5-position check of K_4 extension lemmas
    verts = (1, 2, 3, 4, 5)
    h1_forbid_pos = 0
    h2_forbid_pos = 0
    for pos_idx, v in enumerate(verts, start=1):
        q = tuple(x for x in verts if x != v)
        x1, x2, x3, x4 = q
        q_edges = set(itertools.combinations(q, 2))

        t1 = (x1, x2, x4)
        e1 = set(q_edges) | {(min(u, v), max(u, v)) for u in t1}
        if pos_idx in (1, 3, 4):
            require(contains_ordered(5, e1, H1), f'H1 missing at pos {pos_idx}')
            h1_forbid_pos += 1
        elif pos_idx == 2:
            qn = tuple(sorted(t1 + (v,)))
            require(qn[1] < x2, 'H1 pos 2 did not decrease x2')
        else:
            qn = tuple(sorted(t1 + (v,)))
            require(qn[1] == x2 and qn[3] > x4, 'H1 pos 5 did not increase x4')

        t2 = (x1, x3, x4)
        e2 = set(q_edges) | {(min(u, v), max(u, v)) for u in t2}
        if pos_idx in (2, 3, 4):
            require(contains_ordered(5, e2, H2), f'H2 missing at pos {pos_idx}')
            h2_forbid_pos += 1
        else:
            qn = tuple(sorted(t2 + (v,)))
            require((qn[3] - qn[0]) > (x4 - x1), f'H2 pos {pos_idx} did not increase span')

    em.check('k4_positions_all_five', h1_forbid_pos == 3 and h2_forbid_pos == 3)

    # 3. Constructions for n = 1..CONSTRUCTIONS_N_MAX and saturation for n = 5..SATURATION_N_MAX
    sat_non_edges = 0
    constructions_ok = True
    for n in range(1, CONSTRUCTIONS_N_MAX + 1):
        fn = f_bound(n)
        require(fn == t3(n) + (n - 1) // 3, f'excess mismatch at n={n}')
        g1 = build_g1(n)
        g2 = build_g2(n)
        g2r = set(rev_graph(n, g2))
        require(len(g1) == fn and len(g2) == fn and len(g2r) == fn, f'edge count mismatch at n={n}')
        if n >= 5:
            require(not contains_ordered(n, g1, H1), f'G1({n}) contains H1')
            require(not contains_ordered(n, g2, H2), f'G2({n}) contains H2')
            require(not contains_ordered(n, g2r, H2_REV), f'G2({n})^rev contains H2^rev')
        if 5 <= n <= SATURATION_N_MAX:
            all_pairs = set(itertools.combinations(range(1, n + 1), 2))
            for g, pat in ((g1, H1), (g2, H2), (g2r, H2_REV)):
                for ne in all_pairs - g:
                    require(contains_ordered(n, g | {ne}, pat), f'non-edge {ne} at n={n} failed saturation')
                    sat_non_edges += 1

    em.check('constructions_all_verified', constructions_ok and sat_non_edges > 0)
    em.emit(
        'saturation_non_edges',
        sat_non_edges,
        note='Total single-non-edge additions creating a forbidden copy across G_1, G_2, G_2^rev for 5 <= n <= 10',
    )

    # 4. Exhaustive check over all simple ordered graphs on 1 <= n <= EXHAUSTIVE_N_MAX
    total_graphs_checked = 0
    ext_counts = {}
    for n in range(1, EXHAUSTIVE_N_MAX + 1):
        fn = f_bound(n)
        b1, c1, tot = exhaustive_max_and_count(n, H1)
        b2, c2, _ = exhaustive_max_and_count(n, H2)
        b3, c3, _ = exhaustive_max_and_count(n, H2_REV)
        require(b1 == fn and b2 == fn and b3 == fn, f'exhaustive max mismatch at n={n}')
        require(c2 == c3, f'reversal extremal count mismatch at n={n}')
        total_graphs_checked += tot
        ext_counts[n] = (c1, c2)

    em.check('exhaustive_n1_to_n6_exact', total_graphs_checked == sum(1 << (n * (n - 1) // 2) for n in range(1, EXHAUSTIVE_N_MAX + 1)))
    em.emit(
        'exhaustive_graphs_total',
        total_graphs_checked,
        note='Total simple ordered graphs on 1 <= n <= 6 exhaustively checked per pattern',
    )
    em.emit('ext_count_n5_h1', ext_counts[5][0], note='Number of extremal H_1-free ordered graphs on [5]')
    em.emit('ext_count_n5_h2', ext_counts[5][1], note='Number of extremal H_2-free ordered graphs on [5]')
    em.emit('ext_count_n6_h1', ext_counts[6][0], note='Number of extremal H_1-free ordered graphs on [6]')
    em.emit('ext_count_n6_h2', ext_counts[6][1], note='Number of extremal H_2-free ordered graphs on [6]')

    # 5. Direct declaration census of OrderedC5/Sanity.lean
    n_yes, n_no, n_wit, n_hlp, n_tot = audit_sanity_declarations()
    em.check(
        'sanity_declaration_census',
        n_yes == 19 and n_no == 19 and n_wit == 7 and n_hlp == 13 and n_tot == 58,
    )
    em.emit('sanity_def_tests_total', n_yes + n_no, note='Dedicated positive/negative definition tests (19 _yes + 19 _no) in OrderedC5/Sanity.lean')
    em.emit('sanity_def_tests_pairs', n_yes, note='Positive/negative definition-test pairs (19 _yes and 19 _no) in OrderedC5/Sanity.lean, one pair for each of the 19 structure and def declarations of Defs.lean; its 20th definition, the instance instDecidableSplit, has no pair')
    em.emit('sanity_hyp_witnesses', n_wit, note='Conditional hypothesis-satisfiability witnesses (_nonvacuous) in OrderedC5/Sanity.lean matching OrderedC5/receipt.json')
    em.emit('sanity_helper_lemmas', n_hlp, note='Additional non-vacuity and calibration checks (9 unconditional _nonvacuous checks + 4 helper/calibration lemmas) in OrderedC5/Sanity.lean')
    em.emit('sanity_total_decls', n_tot, note='Total theorem declarations in OrderedC5/Sanity.lean (38 tests + 7 conditional witnesses + 13 additional checks)')

    # 6. Selected exact values for prose / abstract
    em.emit('f_n5', f_bound(5), note='ex_<(5, H) = 9')
    em.emit('f_n6', f_bound(6), note='ex_<(6, H) = 13')
    em.emit('f_n12', f_bound(12), note='ex_<(12, H) = 51')
    em.emit('t3_n12', t3(12), note='t_3(12) = 48')
    em.emit('excess_n12', (12 - 1) // 3, note='floor((12-1)/3) = 3')

    # 7. Table 2 rows (n = 1..12)
    rows = []
    for n in range(1, TABLE_N_MAX + 1):
        a, b, c = n // 3, (n + 2) // 3, (n + 1) // 3
        tn = t3(n)
        ex = (n - 1) // 3
        fn = f_bound(n)
        oeis_str = '---' if n == 1 else str((n - 1) * (n + 2) // 3)
        if n >= 2:
            require((n - 1) * (n + 2) // 3 == fn, f'OEIS shift mismatch at n={n}')
        rows.append(
            f'{n} & $({a},{b},{c})$ & {tn} & {ex} & {fn} & {oeis_str} \\\\'
        )
    em.emit_table('turan_values_rows', '\n'.join(rows))

    em.save()


if __name__ == '__main__':
    main()
