/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OrderedC5

/-!
Axiom footprint of the 80 explicitly listed public library theorems imported
from `OrderedC5`, including all 11 compared theorems (10 listed first and
`turan_reverse` at query 79) plus 69 supporting library theorems;
`OrderedC5/Sanity.lean`, compiler-generated auxiliary theorems, and
`Solution.lean` are not separately queried here (`Solution.lean` re-exports
`OrderedC5` verbatim).
-/

#print axioms OrderedC5.patterns_are_five_cycles
#print axioms OrderedC5.interval_chromatic_four_iff
#print axioms OrderedC5.interval_color_critical
#print axioms OrderedC5.ordered_turan_number
#print axioms OrderedC5.excess_formula
#print axioms OrderedC5.path_construction
#print axioms OrderedC5.star_construction
#print axioms OrderedC5.deletion_triangle_one
#print axioms OrderedC5.deletion_triangle_two
#print axioms OrderedC5.upper_bound
#print axioms OrderedC5.isK4_iff
#print axioms OrderedC5.E_perm
#print axioms OrderedC5.E_le_choose
#print axioms OrderedC5.countP_two
#print axioms OrderedC5.countP_three
#print axioms OrderedC5.delete_two
#print axioms OrderedC5.delete_three
#print axioms OrderedC5.delete_three_of_clique
#print axioms OrderedC5.f_step_two
#print axioms OrderedC5.f_step_three
#print axioms OrderedC5.f_small
#print axioms OrderedC5.perm_of_mem
#print axioms OrderedC5.clique_of_four
#print axioms OrderedC5.deletion_bound
#print axioms OrderedC5.extreme_one
#print axioms OrderedC5.extreme_two
#print axioms OrderedC5.good_one
#print axioms OrderedC5.good_two
#print axioms OrderedC5.E_eq_sum
#print axioms OrderedC5.edgeCount_eq
#print axioms OrderedC5.edgeCount_le
#print axioms OrderedC5.upper_one
#print axioms OrderedC5.upper_two
#print axioms OrderedC5.colorable_mono
#print axioms OrderedC5.chromatic_succ_iff
#print axioms OrderedC5.colorable_iff
#print axioms OrderedC5.colorable_four
#print axioms OrderedC5.colorable_three
#print axioms OrderedC5.graph_ext
#print axioms OrderedC5.cover
#print axioms OrderedC5.good_table
#print axioms OrderedC5.good_all
#print axioms OrderedC5.adj_eq_cyc
#print axioms OrderedC5.cycle_one
#print axioms OrderedC5.cycle_two
#print axioms OrderedC5.cycle_two_rev
#print axioms OrderedC5.chromatic_three_of
#print axioms OrderedC5.critical_one
#print axioms OrderedC5.critical_two
#print axioms OrderedC5.critical_two_rev
#print axioms OrderedC5.pathRel_iff
#print axioms OrderedC5.starRel_iff
#print axioms OrderedC5.pathRel_symm
#print axioms OrderedC5.starRel_symm
#print axioms OrderedC5.pathRel_lt
#print axioms OrderedC5.starRel_lt
#print axioms OrderedC5.pathGraph_free
#print axioms OrderedC5.starGraph_free
#print axioms OrderedC5.E_map
#print axioms OrderedC5.E_range_succ
#print axioms OrderedC5.countP_lt
#print axioms OrderedC5.path_back
#print axioms OrderedC5.star_back
#print axioms OrderedC5.total_first
#print axioms OrderedC5.total_middle
#print axioms OrderedC5.total_last
#print axioms OrderedC5.total_eq
#print axioms OrderedC5.finRange_map_val
#print axioms OrderedC5.pathGraph_edges
#print axioms OrderedC5.starGraph_edges
#print axioms OrderedC5.contains_of_five
#print axioms OrderedC5.free_one_iff
#print axioms OrderedC5.free_two_iff
#print axioms OrderedC5.turan_one
#print axioms OrderedC5.turan_two
#print axioms OrderedC5.reverse_reverse
#print axioms OrderedC5.contains_reverse
#print axioms OrderedC5.edgeCount_reverse
#print axioms OrderedC5.turan_reverse
#print axioms OrderedC5.reverse_two
