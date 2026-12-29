/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OrderedC5.Lower
public import OrderedC5.Classify

@[expose] public section

/-!
# The exact ordered Turán number
-/

namespace OrderedC5

variable {n : Nat}

theorem contains_of_five {H : OrderedGraph 5} (G : OrderedGraph n)
    (p q r s t : Fin n) (h₁ : p < q) (h₂ : q < r) (h₃ : r < s) (h₄ : s < t)
    (h : ∀ i j : Fin 5, H.adj i j = true →
      G.adj (col p q r s t i) (col p q r s t j) = true) : Contains H G := by
  refine ⟨col p q r s t, ?_, h⟩
  intro i j hij
  match i, j with
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 2 | 1, 3 | 1, 4 | 2, 3 | 2, 4 | 3, 4 =>
    simp only [col]; omega
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 1, 0 | 2, 0 | 3, 0 | 4, 0 | 2, 1
  | 3, 1 | 4, 1 | 3, 2 | 4, 2 | 4, 3 => exact absurd hij (by decide)

theorem free_one_iff (G : OrderedGraph n) :
    ¬ Contains H₁ G ↔ FreeOne G.adj := by
  constructor
  · rintro h p q r s t h₁ h₂ h₃ h₄ ⟨e₁, e₂, e₃, e₄, e₅⟩
    refine h (contains_of_five G p q r s t h₁ h₂ h₃ h₄ ?_)
    intro i j
    match i, j with
    | 0, 1 => exact fun _ => e₁
    | 0, 2 => exact fun _ => e₂
    | 1, 3 => exact fun _ => e₃
    | 2, 4 => exact fun _ => e₄
    | 3, 4 => exact fun _ => e₅
    | 1, 0 => exact fun _ => (G.symm _ _).trans e₁
    | 2, 0 => exact fun _ => (G.symm _ _).trans e₂
    | 3, 1 => exact fun _ => (G.symm _ _).trans e₃
    | 4, 2 => exact fun _ => (G.symm _ _).trans e₄
    | 4, 3 => exact fun _ => (G.symm _ _).trans e₅
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 0, 3 | 0, 4 | 1, 2 | 1, 4 | 2, 3
    | 3, 0 | 4, 0 | 2, 1 | 4, 1 | 3, 2 => exact fun h => absurd h (by decide)
  · rintro h ⟨φ, hφ, e⟩
    exact h (φ 0) (φ 1) (φ 2) (φ 3) (φ 4) (hφ _ _ (by decide))
      (hφ _ _ (by decide)) (hφ _ _ (by decide)) (hφ _ _ (by decide))
      ⟨e _ _ (by decide), e _ _ (by decide), e _ _ (by decide),
        e _ _ (by decide), e _ _ (by decide)⟩

theorem free_two_iff (G : OrderedGraph n) :
    ¬ Contains H₂ G ↔ FreeTwo G.adj := by
  constructor
  · rintro h p q r s t h₁ h₂ h₃ h₄ ⟨e₁, e₂, e₃, e₄, e₅⟩
    refine h (contains_of_five G p q r s t h₁ h₂ h₃ h₄ ?_)
    intro i j
    match i, j with
    | 0, 1 => exact fun _ => e₁
    | 0, 2 => exact fun _ => e₂
    | 1, 4 => exact fun _ => e₃
    | 2, 3 => exact fun _ => e₄
    | 3, 4 => exact fun _ => e₅
    | 1, 0 => exact fun _ => (G.symm _ _).trans e₁
    | 2, 0 => exact fun _ => (G.symm _ _).trans e₂
    | 4, 1 => exact fun _ => (G.symm _ _).trans e₃
    | 3, 2 => exact fun _ => (G.symm _ _).trans e₄
    | 4, 3 => exact fun _ => (G.symm _ _).trans e₅
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 0, 3 | 0, 4 | 1, 2 | 1, 3 | 2, 4
    | 3, 0 | 4, 0 | 2, 1 | 3, 1 | 4, 2 => exact fun h => absurd h (by decide)
  · rintro h ⟨φ, hφ, e⟩
    exact h (φ 0) (φ 1) (φ 2) (φ 3) (φ 4) (hφ _ _ (by decide))
      (hφ _ _ (by decide)) (hφ _ _ (by decide)) (hφ _ _ (by decide))
      ⟨e _ _ (by decide), e _ _ (by decide), e _ _ (by decide),
        e _ _ (by decide), e _ _ (by decide)⟩

theorem turan_one (n : Nat) : IsOrderedTuranNumber n H₁ (f n) :=
  ⟨⟨_, (free_one_iff _).mpr (pathGraph_free n _ _), pathGraph_edges n⟩,
    fun G h => upper_one G ((free_one_iff G).mp h)⟩

theorem turan_two (n : Nat) : IsOrderedTuranNumber n H₂ (f n) :=
  ⟨⟨_, (free_two_iff _).mpr (starGraph_free n _ _), starGraph_edges n⟩,
    fun G h => upper_two G ((free_two_iff G).mp h)⟩

/-! ## Reversal -/

theorem reverse_reverse (G : OrderedGraph n) : G.reverse.reverse = G :=
  graph_ext fun i j => by simp [OrderedGraph.reverse]

theorem contains_reverse {k : Nat} {H : OrderedGraph k} {G : OrderedGraph n}
    (h : Contains H G) : Contains H.reverse G.reverse := by
  obtain ⟨φ, hφ, e⟩ := h
  refine ⟨fun i => (φ i.rev).rev, ?_, ?_⟩
  · intro i j hij
    exact Fin.rev_lt_rev.mpr (hφ _ _ (Fin.rev_lt_rev.mpr hij))
  · intro i j hij
    simpa [OrderedGraph.reverse] using e _ _ hij

theorem edgeCount_reverse (G : OrderedGraph n) :
    G.reverse.edgeCount = G.edgeCount := by
  rw [edgeCount_eq, edgeCount_eq]
  show E (fun i j : Fin n => G.adj i.rev j.rev) _ = _
  rw [E_map (fun i : Fin n => i.rev) G.adj]
  apply E_perm G.symm
  rw [← List.finRange_reverse]
  exact List.reverse_perm _

/-- Reversing the pattern does not change the ordered Turán number. -/
theorem turan_reverse {k m : Nat} {H : OrderedGraph k}
    (h : IsOrderedTuranNumber n H m) :
    IsOrderedTuranNumber n H.reverse m := by
  obtain ⟨⟨G, hG, hm⟩, hu⟩ := h
  refine ⟨⟨G.reverse, ?_, by rw [edgeCount_reverse, hm]⟩, ?_⟩
  · intro hc
    have := contains_reverse hc
    rw [reverse_reverse, reverse_reverse] at this
    exact hG this
  · intro G' hG'
    rw [← edgeCount_reverse]
    apply hu
    intro hc
    have := contains_reverse hc
    rw [reverse_reverse] at this
    exact hG' this

/-- The count of two classes of patterns up to reversal rests on this identity,
`reverse_two` and `patterns_are_five_cycles`. -/
theorem reverse_one : H₁.reverse = H₁ := graph_ext (by decide)

theorem reverse_two : H₂.reverse = H₂rev := graph_ext (by decide)

/-- The three patterns are 5-cycles and are pairwise distinct. -/
theorem patterns_are_five_cycles :
    (IsFiveCycle H₁ ∧ IsFiveCycle H₂ ∧ IsFiveCycle H₂rev) ∧
      H₁ ≠ H₂ ∧ H₁ ≠ H₂rev ∧ H₂ ≠ H₂rev :=
  ⟨⟨cycle_one, cycle_two, cycle_two_rev⟩,
    fun h => absurd (congrArg (fun G => G.adj 1 3) h) (by decide),
    fun h => absurd (congrArg (fun G => G.adj 1 3) h) (by decide),
    fun h => absurd (congrArg (fun G => G.adj 1 4) h) (by decide)⟩

/-- **Main theorem.** Every 5-cycle of interval chromatic number 4 has
ordered Turán number `⌊max(0, n² + n - 1)/3⌋` (0 at `n = 0`, `⌊(n² + n - 1)/3⌋` for `n ≥ 1`) for every `n`. -/
theorem ordered_turan_number (n : Nat) (H : OrderedGraph 5)
    (hH : IsFiveCycle H) (h4 : IsIntervalChromaticNumber H 4) :
    IsOrderedTuranNumber n H ((n ^ 2 + n - 1) / 3) := by
  rcases (interval_chromatic_four_iff H hH).mp h4 with rfl | rfl | rfl
  · exact turan_one n
  · exact turan_two n
  · rw [← reverse_two]; exact turan_reverse (turan_two n)

/-- For every `n : Nat`, `⌊max(0, n² + n - 1)/3⌋ = ⌊n²/3⌋ + ⌊max(0, n - 1)/3⌋` (0 at `n = 0`, excess `⌊(n - 1)/3⌋` over `⌊n²/3⌋` for `n ≥ 1`). -/
theorem excess_formula (n : Nat) :
    (n ^ 2 + n - 1) / 3 = n ^ 2 / 3 + (n - 1) / 3 := by
  have hk : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 := ⟨n / 3, by omega⟩
  obtain ⟨k, rfl | rfl | rfl⟩ := hk
  · rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rfl
    · have : (3 * k) ^ 2 = 9 * (k * k) := by
        rw [Nat.pow_two, Nat.mul_mul_mul_comm]
      omega
  · have : (3 * k + 1) ^ 2 = 9 * (k * k) + 6 * k + 1 := by
      have : 3 * k * (3 * k) = 9 * (k * k) := Nat.mul_mul_mul_comm ..
      simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]; omega
    omega
  · have : (3 * k + 2) ^ 2 = 9 * (k * k) + 12 * k + 4 := by
      have : 3 * k * (3 * k) = 9 * (k * k) := Nat.mul_mul_mul_comm ..
      simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]; omega
    omega

end OrderedC5
