/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OrderedC5.Lemmas

@[expose] public section

/-!
# Witnesses for the hypotheses and tests of the definitions
-/

namespace OrderedC5Sanity

open OrderedC5

/-! ## The hypotheses can be satisfied -/

theorem chromatic_one : IsIntervalChromaticNumber H₁ 4 :=
  (interval_chromatic_four_iff H₁ cycle_one).mpr (Or.inl rfl)

/-- The ordered 5-cycle that visits the vertices in increasing order. -/
def plainCycle : OrderedGraph 5 :=
  ofEdges 5 [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]

theorem plainCycle_cycle : IsFiveCycle plainCycle :=
  ⟨fun i => i, fun _ _ h => h, by decide⟩

theorem plainCycle_not_pattern :
    plainCycle ≠ H₁ ∧ plainCycle ≠ H₂ ∧ plainCycle ≠ H₂rev :=
  ⟨fun e => absurd (congrArg (fun G : OrderedGraph 5 => G.adj 1 2) e)
      (by decide),
    fun e => absurd (congrArg (fun G : OrderedGraph 5 => G.adj 1 2) e)
      (by decide),
    fun e => absurd (congrArg (fun G : OrderedGraph 5 => G.adj 2 3) e)
      (by decide)⟩

theorem patterns_are_five_cycles_nonvacuous :
    IsFiveCycle plainCycle ∧
      plainCycle ≠ H₁ ∧ plainCycle ≠ H₂ ∧ plainCycle ≠ H₂rev :=
  ⟨plainCycle_cycle, plainCycle_not_pattern⟩

theorem interval_chromatic_four_iff_nonvacuous :
    ∃ (H : OrderedGraph 5), ∃ (_ : IsFiveCycle H), True :=
  ⟨plainCycle, plainCycle_cycle, trivial⟩

/-- Both sides of the equivalence occur among 5-cycles. -/
theorem interval_chromatic_four_iff_both_sides :
    (IsFiveCycle H₁ ∧ IsIntervalChromaticNumber H₁ 4) ∧
      (IsFiveCycle plainCycle ∧ ¬ IsIntervalChromaticNumber plainCycle 4) :=
  ⟨⟨cycle_one, chromatic_one⟩, plainCycle_cycle, fun h =>
    ((interval_chromatic_four_iff plainCycle plainCycle_cycle).mp h).elim
      plainCycle_not_pattern.1 fun h => h.elim plainCycle_not_pattern.2.1
        plainCycle_not_pattern.2.2⟩

theorem interval_color_critical_nonvacuous :
    ∃ (H : OrderedGraph 5), ∃ (_ : IsFiveCycle H),
      ∃ (_ : IsIntervalChromaticNumber H 4), True :=
  ⟨H₂, cycle_two, (interval_chromatic_four_iff H₂ cycle_two).mpr
    (Or.inr (Or.inl rfl)), trivial⟩

theorem ordered_turan_number_nonvacuous :
    ∃ (_ : Nat), ∃ (H : OrderedGraph 5), ∃ (_ : IsFiveCycle H),
      ∃ (_ : IsIntervalChromaticNumber H 4), True :=
  ⟨7, H₂rev, cycle_two_rev,
    (interval_chromatic_four_iff H₂rev cycle_two_rev).mpr
      (Or.inr (Or.inr rfl)), trivial⟩

theorem excess_formula_nonvacuous :
    IsOrderedTuranNumber 7 H₁ (7 ^ 2 / 3 + (7 - 1) / 3) := by
  rw [← excess_formula]; exact turan_one 7

theorem path_construction_nonvacuous :
    ¬ Contains H₁ (pathGraph 7 2 3) ∧ (pathGraph 7 2 3).edgeCount = 18 :=
  ⟨(path_construction 7).1 2 3, by decide⟩

theorem star_construction_nonvacuous :
    ¬ Contains H₂ (starGraph 7 2 3) ∧ (starGraph 7 2 3).edgeCount = 18 :=
  ⟨(star_construction 7).1 2 3, by decide⟩

theorem turan_reverse_nonvacuous :
    ∃ (n : Nat), ∃ (k : Nat), ∃ (m : Nat), ∃ (H : OrderedGraph k),
      ∃ (_ : IsOrderedTuranNumber n H m), True :=
  ⟨7, 5, 18, H₂, turan_two 7, trivial⟩

theorem deletion_triangle_one_nonvacuous :
    ∃ (n : Nat), ∃ (G : OrderedGraph n), ∃ (_ : ¬ Contains H₁ G),
      ∃ (_ : ∃ a b c d, IsK4 G a b c d), True :=
  ⟨7, pathGraph 7 2 3, (path_construction 7).1 2 3,
    ⟨0, 2, 3, 5, by unfold IsK4; decide⟩, trivial⟩

theorem deletion_triangle_two_nonvacuous :
    ∃ (n : Nat), ∃ (G : OrderedGraph n), ∃ (_ : ¬ Contains H₂ G),
      ∃ (_ : ∃ a b c d, IsK4 G a b c d), True :=
  ⟨7, starGraph 7 2 3, (star_construction 7).1 2 3,
    ⟨0, 2, 3, 5, by unfold IsK4; decide⟩, trivial⟩

theorem upper_bound_nonvacuous :
    ∃ (n : Nat), ∃ (G : OrderedGraph n),
      ∃ (_ : ¬ Contains H₁ G ∨ ¬ Contains H₂ G), True :=
  ⟨7, pathGraph 7 2 3, Or.inl ((path_construction 7).1 2 3), trivial⟩

theorem critical_one_nonvacuous : H₁.adj 0 1 = true := by decide

theorem critical_two_nonvacuous : H₂.adj 2 3 = true := by decide

theorem critical_two_rev_nonvacuous : H₂rev.adj 1 2 = true := by decide

theorem pattern_reversals_nonvacuous : H₂.reverse ≠ H₂ := by
  rw [pattern_reversals.2.1]
  exact patterns_are_five_cycles.2.2.2.symm

theorem reversed_star_construction_nonvacuous :
    ¬ Contains H₂rev (starGraph 7 2 3).reverse ∧
      (starGraph 7 2 3).reverse.edgeCount = 18 :=
  reversed_star_construction 7

/-! ## Tests of the definitions -/

theorem graph_yes : ∃ G : OrderedGraph 2, G.adj 0 1 = true :=
  ⟨ofEdges 2 [(0, 1)], by decide⟩

theorem graph_no : ¬ ∃ G : OrderedGraph 1, G.adj 0 0 = true :=
  fun ⟨G, h⟩ => by rw [G.irrefl] at h; exact Bool.noConfusion h

theorem edgeCount_yes : H₁.edgeCount = 5 := by decide

theorem edgeCount_no : H₁.edgeCount ≠ 10 := by decide

theorem contains_yes : Contains H₁ H₁ :=
  ⟨fun i => i, fun _ _ h => h, fun _ _ h => h⟩

theorem contains_no : ¬ Contains H₁ H₂ := by
  rw [free_one_iff]
  rintro p q r s t h₁ h₂ h₃ h₄ ⟨-, -, e, -, -⟩
  have : q = 1 := by omega
  have : s = 3 := by omega
  subst q s
  exact absurd e (by decide)

theorem turan_yes : IsOrderedTuranNumber 7 H₁ 18 := turan_one 7

theorem turan_no : ¬ IsOrderedTuranNumber 7 H₁ 19 := by
  rintro ⟨⟨G, hG, hm⟩, -⟩
  have := (turan_one 7).2 G hG
  rw [hm] at this
  exact absurd this (by decide)

theorem colorable_yes : IntervalColorable H₁ 4 := chromatic_one.1

theorem colorable_no : ¬ IntervalColorable H₁ 3 :=
  chromatic_one.2 3 (by decide)

theorem chromatic_yes : IsIntervalChromaticNumber H₂ 4 :=
  (interval_chromatic_four_iff H₂ cycle_two).mpr (Or.inr (Or.inl rfl))

theorem chromatic_no : ¬ IsIntervalChromaticNumber H₁ 3 :=
  fun h => colorable_no h.1

theorem fiveCycle_yes : IsFiveCycle H₂ := cycle_two

theorem fiveCycle_no : ¬ IsFiveCycle (ofEdges 5 [(0, 1)]) := by
  rintro ⟨σ, hσ, h⟩
  have key : ∀ a b c : Fin 5, (ofEdges 5 [(0, 1)]).adj a b = true →
      (ofEdges 5 [(0, 1)]).adj b c = true → a = c := by decide
  have := hσ 0 2 (key _ (σ 1) _ ((h 0 1).mpr (by decide))
    ((h 1 2).mpr (by decide)))
  exact absurd this (by decide)

theorem ofEdges_yes : (ofEdges 3 [(0, 1)]).adj 1 0 = true := by decide

theorem ofEdges_no : ¬ (ofEdges 3 [(0, 1)]).adj 0 2 = true := by decide

theorem deleteEdge_yes : (H₁.deleteEdge 1 0).edgeCount = 4 := by decide

theorem deleteEdge_no : ¬ (H₁.deleteEdge 0 1).adj 1 0 = true := by decide

theorem one_yes : H₁.adj 1 3 = true := by decide

theorem one_no : ¬ H₁.adj 1 4 = true := by decide

theorem two_yes : H₂.adj 1 4 = true := by decide

theorem two_no : ¬ H₂.adj 1 3 = true := by decide

theorem two_rev_yes : H₂rev.adj 0 3 = true := by decide

theorem two_rev_no : ¬ H₂rev.adj 0 2 = true := by decide

theorem reverse_yes : H₂.reverse = H₂rev := reverse_two

theorem reverse_no : H₁.reverse ≠ H₂ :=
  fun e => absurd (congrArg (fun G : OrderedGraph 5 => G.adj 1 3) e)
    (by decide)

theorem split_yes : Split 2 3 0 2 := by decide

theorem split_no : ¬ Split 2 3 2 4 := by decide

theorem pathRel_yes : pathRel 2 3 3 4 = true := by decide

theorem pathRel_no : ¬ pathRel 2 3 2 4 = true := by decide

theorem starRel_yes : starRel 2 3 2 4 = true := by decide

theorem starRel_no : ¬ starRel 2 3 3 4 = true := by decide

theorem pathGraph_yes : (pathGraph 7 2 3).adj 3 4 = true := by decide

theorem pathGraph_no : ¬ (pathGraph 7 2 3).adj 2 4 = true := by decide

theorem starGraph_yes : (starGraph 7 2 3).adj 2 4 = true := by decide

theorem starGraph_no : ¬ (starGraph 7 2 3).adj 3 4 = true := by decide

theorem isK4_yes : IsK4 (pathGraph 7 2 3) 0 2 3 5 := by unfold IsK4; decide

theorem isK4_no : ¬ IsK4 (pathGraph 7 2 3) 0 2 4 5 := by
  unfold IsK4; decide

end OrderedC5Sanity
