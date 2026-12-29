/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OrderedC5.Defs

@[expose] public section

/-!
# Interval chromatic numbers of five-vertex ordered graphs
-/

namespace OrderedC5

theorem colorable_mono {k : Nat} {H : OrderedGraph k} {r s : Nat}
    (h : r ≤ s) : IntervalColorable H r → IntervalColorable H s := by
  rintro ⟨c, hc, hp⟩
  refine ⟨fun i => Fin.castLE h (c i), fun i j hij => hc i j hij, ?_⟩
  intro i j hij e
  exact hp i j hij (Fin.ext (by simpa using congrArg Fin.val e))

/-- `χ = r + 1` exactly when `r + 1` colours suffice and `r` do not. -/
theorem chromatic_succ_iff {k : Nat} (H : OrderedGraph k) (r : Nat) :
    IsIntervalChromaticNumber H (r + 1) ↔
      IntervalColorable H (r + 1) ∧ ¬ IntervalColorable H r := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁, h₂ r (by omega)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁, fun s hs h => h₂ (colorable_mono (by omega) h)⟩

/-- The colouring of five vertices with listed colours. -/
def col {r : Nat} (c₀ c₁ c₂ c₃ c₄ : Fin r) (i : Fin 5) : Fin r :=
  match i with
  | 0 => c₀
  | 1 => c₁
  | 2 => c₂
  | 3 => c₃
  | 4 => c₄

/-- Colourability written with five colours instead of a function. -/
theorem colorable_iff (H : OrderedGraph 5) (r : Nat) :
    IntervalColorable H r ↔ ∃ c₀ c₁ c₂ c₃ c₄ : Fin r,
      (c₀ ≤ c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ c₃ ∧ c₃ ≤ c₄) ∧
      (H.adj 0 1 = true → c₀ ≠ c₁) ∧ (H.adj 0 2 = true → c₀ ≠ c₂) ∧
      (H.adj 0 3 = true → c₀ ≠ c₃) ∧ (H.adj 0 4 = true → c₀ ≠ c₄) ∧
      (H.adj 1 2 = true → c₁ ≠ c₂) ∧ (H.adj 1 3 = true → c₁ ≠ c₃) ∧
      (H.adj 1 4 = true → c₁ ≠ c₄) ∧ (H.adj 2 3 = true → c₂ ≠ c₃) ∧
      (H.adj 2 4 = true → c₂ ≠ c₄) ∧ (H.adj 3 4 = true → c₃ ≠ c₄) := by
  constructor
  · rintro ⟨c, hc, hp⟩
    exact ⟨c 0, c 1, c 2, c 3, c 4,
      ⟨hc _ _ (by decide), hc _ _ (by decide), hc _ _ (by decide),
        hc _ _ (by decide)⟩,
      hp _ _, hp _ _, hp _ _, hp _ _, hp _ _, hp _ _, hp _ _, hp _ _,
      hp _ _, hp _ _⟩
  · rintro ⟨c₀, c₁, c₂, c₃, c₄, ⟨m₁, m₂, m₃, m₄⟩, p₁, p₂, p₃, p₄, p₅, p₆,
      p₇, p₈, p₉, p₀⟩
    refine ⟨col c₀ c₁ c₂ c₃ c₄, ?_, ?_⟩
    · intro i j hij
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => exact Nat.le_refl _
      | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 2 | 1, 3 | 1, 4 | 2, 3 | 2, 4
      | 3, 4 => simp only [col]; omega
      | 1, 0 | 2, 0 | 3, 0 | 4, 0 | 2, 1 | 3, 1 | 4, 1 | 3, 2 | 4, 2
      | 4, 3 => exact absurd hij (by decide)
    · intro i j hij
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 =>
        rw [H.irrefl] at hij; exact Bool.noConfusion hij
      | 0, 1 => exact p₁ hij
      | 0, 2 => exact p₂ hij
      | 0, 3 => exact p₃ hij
      | 0, 4 => exact p₄ hij
      | 1, 2 => exact p₅ hij
      | 1, 3 => exact p₆ hij
      | 1, 4 => exact p₇ hij
      | 2, 3 => exact p₈ hij
      | 2, 4 => exact p₉ hij
      | 3, 4 => exact p₀ hij
      | 1, 0 => rw [H.symm] at hij; exact (p₁ hij).symm
      | 2, 0 => rw [H.symm] at hij; exact (p₂ hij).symm
      | 3, 0 => rw [H.symm] at hij; exact (p₃ hij).symm
      | 4, 0 => rw [H.symm] at hij; exact (p₄ hij).symm
      | 2, 1 => rw [H.symm] at hij; exact (p₅ hij).symm
      | 3, 1 => rw [H.symm] at hij; exact (p₆ hij).symm
      | 4, 1 => rw [H.symm] at hij; exact (p₇ hij).symm
      | 3, 2 => rw [H.symm] at hij; exact (p₈ hij).symm
      | 4, 2 => rw [H.symm] at hij; exact (p₉ hij).symm
      | 4, 3 => rw [H.symm] at hij; exact (p₀ hij).symm

/-- Four colours suffice exactly when some two consecutive vertices are not
adjacent. -/
theorem colorable_four (H : OrderedGraph 5) : IntervalColorable H 4 ↔
    ¬ (H.adj 0 1 = true ∧ H.adj 1 2 = true ∧ H.adj 2 3 = true ∧
      H.adj 3 4 = true) := by
  rw [colorable_iff]
  constructor
  · rintro ⟨c₀, c₁, c₂, c₃, c₄, hm, p₁, -, -, -, p₅, -, -, p₈, -, p₀⟩
      ⟨e₁, e₂, e₃, e₄⟩
    have := p₁ e₁; have := p₅ e₂; have := p₈ e₃; have := p₀ e₄
    omega
  · intro h
    by_cases h₁ : H.adj 0 1 = true
    · by_cases h₂ : H.adj 1 2 = true
      · by_cases h₃ : H.adj 2 3 = true
        · have h₄ : ¬ H.adj 3 4 = true := fun h₄ => h ⟨h₁, h₂, h₃, h₄⟩
          exact ⟨0, 1, 2, 3, 3, by decide, by simp [h₄]⟩
        · exact ⟨0, 1, 2, 2, 3, by decide, by simp [h₃]⟩
      · exact ⟨0, 1, 1, 2, 3, by decide, by simp [h₂]⟩
    · exact ⟨0, 0, 1, 2, 3, by decide, by simp [h₁]⟩

/-- The six ways to choose two cuts among the four gaps to form three nonempty
consecutive intervals. Each test checks only pairs within the same interval.
Together the six tests inspect seven distinct pairs. -/
def three (H : OrderedGraph 5) : Bool :=
  (!H.adj 0 1 && !H.adj 0 2 && !H.adj 1 2) ||
  (!H.adj 1 2 && !H.adj 1 3 && !H.adj 2 3) ||
  (!H.adj 2 3 && !H.adj 2 4 && !H.adj 3 4) ||
  (!H.adj 0 1 && !H.adj 2 3) || (!H.adj 0 1 && !H.adj 3 4) ||
  (!H.adj 1 2 && !H.adj 3 4)

theorem colorable_three (H : OrderedGraph 5) :
    IntervalColorable H 3 ↔ three H = true := by
  rw [colorable_iff]
  constructor
  · rintro ⟨c₀, c₁, c₂, c₃, c₄, hm, p₁, p₂, -, -, p₅, p₆, -, p₈, p₉, p₀⟩
    have hc := c₄.isLt
    simp only [three]
    cases e₁ : H.adj 0 1 <;> cases e₂ : H.adj 0 2 <;>
      cases e₅ : H.adj 1 2 <;> cases e₆ : H.adj 1 3 <;>
      cases e₈ : H.adj 2 3 <;> cases e₉ : H.adj 2 4 <;>
      cases e₀ : H.adj 3 4 <;>
      simp only [e₁, e₂, e₅, e₆, e₈, e₉, e₀, true_implies] at * <;>
      first
      | rfl
      | (exfalso; omega)
  · intro h
    simp only [three, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true'] at h
    rcases h with ((((⟨⟨h₁, h₂⟩, h₃⟩ | ⟨⟨h₁, h₂⟩, h₃⟩) | ⟨⟨h₁, h₂⟩, h₃⟩) |
      ⟨h₁, h₂⟩) | ⟨h₁, h₂⟩) | ⟨h₁, h₂⟩
    · exact ⟨0, 0, 0, 1, 2, by decide, by simp [h₁, h₂, h₃]⟩
    · exact ⟨0, 1, 1, 1, 2, by decide, by simp [h₁, h₂, h₃]⟩
    · exact ⟨0, 1, 2, 2, 2, by decide, by simp [h₁, h₂, h₃]⟩
    · exact ⟨0, 0, 1, 1, 2, by decide, by simp [h₁, h₂]⟩
    · exact ⟨0, 0, 1, 2, 2, by decide, by simp [h₁, h₂]⟩
    · exact ⟨0, 1, 1, 2, 2, by decide, by simp [h₁, h₂]⟩

/-! ## The cycles -/

/-- Adjacency in the cycle through `s₀, s₁, s₂, s₃, s₄`. -/
def cyc (s₀ s₁ s₂ s₃ s₄ x y : Fin 5) : Bool :=
  let e (u v : Fin 5) : Bool :=
    (decide (x = u) && decide (y = v)) || (decide (x = v) && decide (y = u))
  e s₀ s₁ || e s₁ s₂ || e s₂ s₃ || e s₃ s₄ || e s₄ s₀

theorem graph_ext {n : Nat} {G H : OrderedGraph n}
    (h : ∀ i j, G.adj i j = H.adj i j) : G = H := by
  cases G; cases H
  congr
  funext i j
  exact h i j

theorem cover : ∀ s₀ s₁ : Fin 5, s₀ ≠ s₁ → ∀ s₂, s₀ ≠ s₂ → s₁ ≠ s₂ →
    ∀ s₃, s₀ ≠ s₃ → s₁ ≠ s₃ → s₂ ≠ s₃ → ∀ s₄, s₀ ≠ s₄ → s₁ ≠ s₄ →
    s₂ ≠ s₄ → s₃ ≠ s₄ → ∀ x, x = s₀ ∨ x = s₁ ∨ x = s₂ ∨ x = s₃ ∨ x = s₄ := by
  decide

/-- The Boolean statement of the classification for the cycle of `σ`. -/
def good (s₀ s₁ s₂ s₃ s₄ : Fin 5) : Bool :=
  let a := cyc s₀ s₁ s₂ s₃ s₄
  let four := !(a 0 1 && a 1 2 && a 2 3 && a 3 4)
  let three := (!a 0 1 && !a 0 2 && !a 1 2) || (!a 1 2 && !a 1 3 && !a 2 3) ||
    (!a 2 3 && !a 2 4 && !a 3 4) || (!a 0 1 && !a 2 3) ||
    (!a 0 1 && !a 3 4) || (!a 1 2 && !a 3 4)
  let same (H : OrderedGraph 5) : Bool :=
    decide (∀ i j, a i j = H.adj i j)
  (four && !three) == (same H₁ || same H₂ || same H₂rev)

theorem good_table : ∀ s₀ s₁ s₂ s₃ s₄ : Fin 5,
    (decide (s₀ = s₁) || decide (s₀ = s₂) || decide (s₀ = s₃) ||
      decide (s₀ = s₄) || decide (s₁ = s₂) || decide (s₁ = s₃) ||
      decide (s₁ = s₄) || decide (s₂ = s₃) || decide (s₂ = s₄) ||
      decide (s₃ = s₄) || good s₀ s₁ s₂ s₃ s₄) = true := by
  decide +kernel

theorem good_all {s₀ s₁ s₂ s₃ s₄ : Fin 5} (h₀₁ : s₀ ≠ s₁) (h₀₂ : s₀ ≠ s₂)
    (h₀₃ : s₀ ≠ s₃) (h₀₄ : s₀ ≠ s₄) (h₁₂ : s₁ ≠ s₂) (h₁₃ : s₁ ≠ s₃)
    (h₁₄ : s₁ ≠ s₄) (h₂₃ : s₂ ≠ s₃) (h₂₄ : s₂ ≠ s₄) (h₃₄ : s₃ ≠ s₄) :
    good s₀ s₁ s₂ s₃ s₄ = true := by
  simpa only [h₀₁, h₀₂, h₀₃, h₀₄, h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄,
    decide_false, Bool.false_or] using good_table s₀ s₁ s₂ s₃ s₄

theorem adj_eq_cyc {H : OrderedGraph 5} {σ : Fin 5 → Fin 5}
    (hσ : ∀ i j, σ i = σ j → i = j)
    (h : ∀ i j, H.adj (σ i) (σ j) = true ↔ (j = i + 1 ∨ i = j + 1)) :
    ∀ x y, H.adj x y = cyc (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) x y := by
  have ne : ∀ i j, i ≠ j → σ i ≠ σ j := fun i j hij e => hij (hσ i j e)
  have cov := cover (σ 0) (σ 1) (ne _ _ (by decide)) (σ 2)
    (ne _ _ (by decide)) (ne _ _ (by decide)) (σ 3) (ne _ _ (by decide))
    (ne _ _ (by decide)) (ne _ _ (by decide)) (σ 4) (ne _ _ (by decide))
    (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
  have cov' : ∀ x, ∃ i, x = σ i := by
    intro x
    rcases cov x with e | e | e | e | e
    · exact ⟨0, e⟩
    · exact ⟨1, e⟩
    · exact ⟨2, e⟩
    · exact ⟨3, e⟩
    · exact ⟨4, e⟩
  intro x y
  obtain ⟨i, rfl⟩ := cov' x
  obtain ⟨j, rfl⟩ := cov' y
  have inj : ∀ a b, (σ a = σ b) = (a = b) := fun a b =>
    propext ⟨hσ a b, fun e => by rw [e]⟩
  rw [Bool.eq_iff_iff, h]
  simp only [cyc, inj]
  revert i j
  decide

/-- The classification of the 5-cycles of interval chromatic number 4. -/
theorem interval_chromatic_four_iff (H : OrderedGraph 5)
    (hH : IsFiveCycle H) :
    IsIntervalChromaticNumber H 4 ↔ H = H₁ ∨ H = H₂ ∨ H = H₂rev := by
  obtain ⟨σ, hσ, h⟩ := hH
  have hc := adj_eq_cyc hσ h
  have ne : ∀ i j, i ≠ j → σ i ≠ σ j := fun i j hij e => hij (hσ i j e)
  have key := good_all (ne 0 1 (by decide)) (ne 0 2 (by decide))
    (ne 0 3 (by decide)) (ne 0 4 (by decide)) (ne 1 2 (by decide))
    (ne 1 3 (by decide)) (ne 1 4 (by decide)) (ne 2 3 (by decide))
    (ne 2 4 (by decide)) (ne 3 4 (by decide))
  simp only [good, ← hc] at key
  have same : ∀ K : OrderedGraph 5,
      decide (∀ i j, H.adj i j = K.adj i j) = true ↔ H = K := by
    intro K
    rw [decide_eq_true_eq]
    exact ⟨graph_ext, fun e i j => by rw [e]⟩
  rw [chromatic_succ_iff H 3, colorable_four, colorable_three]
  rw [← same H₁, ← same H₂, ← same H₂rev]
  rw [beq_iff_eq, Bool.eq_iff_iff] at key
  rw [Bool.or_eq_true, Bool.or_eq_true, or_assoc] at key
  refine Iff.trans ?_ key
  unfold three
  generalize H.adj 0 1 = b₁, H.adj 0 2 = b₂, H.adj 1 2 = b₃,
    H.adj 1 3 = b₄, H.adj 2 3 = b₅, H.adj 2 4 = b₆, H.adj 3 4 = b₇
  revert b₁ b₂ b₃ b₄ b₅ b₆ b₇
  decide

theorem cycle_one : IsFiveCycle H₁ :=
  ⟨col 0 1 3 4 2, by decide, by decide⟩

theorem cycle_two : IsFiveCycle H₂ :=
  ⟨col 0 1 4 3 2, by decide, by decide⟩

theorem cycle_two_rev : IsFiveCycle H₂rev :=
  ⟨col 0 1 2 4 3, by decide, by decide⟩

theorem chromatic_three_of (H : OrderedGraph 5) (h : three H = true)
    (h₂ : ¬ IntervalColorable H 2) : IsIntervalChromaticNumber H 3 :=
  (chromatic_succ_iff H 2).mpr ⟨(colorable_three H).mpr h, h₂⟩

/-- Deleting edge 12 from `H₁` in the paper’s labels gives interval chromatic number 3. -/
theorem critical_one : IsIntervalChromaticNumber (H₁.deleteEdge 0 1) 3 := by
  apply chromatic_three_of _ (by decide)
  rintro ⟨c, hc, hp⟩
  have := hp 0 2 (by decide); have := hp 2 4 (by decide)
  have := hc 0 2 (by decide); have := hc 2 4 (by decide)
  omega

/-- Deleting edge 34 from `H₂` in the paper’s labels gives interval chromatic number 3. -/
theorem critical_two : IsIntervalChromaticNumber (H₂.deleteEdge 2 3) 3 := by
  apply chromatic_three_of _ (by decide)
  rintro ⟨c, hc, hp⟩
  have := hp 0 1 (by decide); have := hp 1 4 (by decide)
  have := hc 0 1 (by decide); have := hc 1 4 (by decide)
  omega

/-- Deleting edge 23 from `H₂rev` in the paper’s labels gives interval chromatic number 3. -/
theorem critical_two_rev :
    IsIntervalChromaticNumber (H₂rev.deleteEdge 1 2) 3 := by
  apply chromatic_three_of _ (by decide)
  rintro ⟨c, hc, hp⟩
  have := hp 0 3 (by decide); have := hp 3 4 (by decide)
  have := hc 0 3 (by decide); have := hc 3 4 (by decide)
  omega

/-- Each of the three patterns has an edge whose removal lowers the interval
chromatic number from 4 to 3. -/
theorem interval_color_critical (H : OrderedGraph 5) (hH : IsFiveCycle H)
    (h4 : IsIntervalChromaticNumber H 4) :
    ∃ a b : Fin 5, H.adj a b = true ∧
      IsIntervalChromaticNumber (H.deleteEdge a b) 3 := by
  rcases (interval_chromatic_four_iff H hH).mp h4 with rfl | rfl | rfl
  · exact ⟨0, 1, by decide, critical_one⟩
  · exact ⟨2, 3, by decide, critical_two⟩
  · exact ⟨1, 2, by decide, critical_two_rev⟩

end OrderedC5
