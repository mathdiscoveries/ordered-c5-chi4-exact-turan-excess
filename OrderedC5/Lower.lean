/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OrderedC5.Extremal

@[expose] public section

/-!
# The constructions: a Turán graph with extra edges in the middle interval
-/

namespace OrderedC5

theorem pathRel_iff {a b i j : Nat} : pathRel a b i j = true ↔
    ((i < a ∧ a ≤ j) ∨ (i < a + b ∧ a + b ≤ j)) ∨
    ((j < a ∧ a ≤ i) ∨ (j < a + b ∧ a + b ≤ i)) ∨
    (a ≤ i ∧ j = i + 1 ∧ j < a + b) ∨ (a ≤ j ∧ i = j + 1 ∧ i < a + b) := by
  unfold pathRel; rw [decide_eq_true_iff]; exact Iff.rfl

theorem starRel_iff {a b i j : Nat} : starRel a b i j = true ↔
    ((i < a ∧ a ≤ j) ∨ (i < a + b ∧ a + b ≤ j)) ∨
    ((j < a ∧ a ≤ i) ∨ (j < a + b ∧ a + b ≤ i)) ∨
    (i = a ∧ a < j ∧ j < a + b) ∨ (j = a ∧ a < i ∧ i < a + b) := by
  unfold starRel; rw [decide_eq_true_iff]; exact Iff.rfl

theorem pathRel_symm (a b i j : Nat) : pathRel a b i j = pathRel a b j i := by
  unfold pathRel; rw [decide_eq_decide]; unfold Split; omega

theorem starRel_symm (a b i j : Nat) : starRel a b i j = starRel a b j i := by
  unfold starRel; rw [decide_eq_decide]; unfold Split; omega

theorem pathRel_lt {a b i j : Nat} (h : i < j) (e : pathRel a b i j = true) :
    Split a b i j ∨ (a ≤ i ∧ j = i + 1 ∧ j < a + b) := by
  rw [pathRel_iff] at e; unfold Split; omega

theorem starRel_lt {a b i j : Nat} (h : i < j) (e : starRel a b i j = true) :
    Split a b i j ∨ (i = a ∧ j < a + b) := by
  rw [starRel_iff] at e; unfold Split; omega

theorem pathGraph_free (n a b : Nat) : FreeOne (pathGraph n a b).adj := by
  rintro p q r s t h₁ h₂ h₃ h₄ ⟨e₁, e₂, e₃, e₄, e₅⟩
  have e₁ := pathRel_lt h₁ e₁
  have e₂ := pathRel_lt (Nat.lt_trans h₁ h₂) e₂
  have e₃ := pathRel_lt (Nat.lt_trans h₂ h₃) e₃
  have e₄ := pathRel_lt (Nat.lt_trans h₃ h₄) e₄
  have e₅ := pathRel_lt h₄ e₅
  simp only [Split] at e₁ e₂ e₃ e₄ e₅
  have h₁ : p.val < q.val := h₁
  have h₂ : q.val < r.val := h₂
  have h₃ : r.val < s.val := h₃
  have h₄ : s.val < t.val := h₄
  omega

theorem starGraph_free (n a b : Nat) : FreeTwo (starGraph n a b).adj := by
  rintro p q r s t h₁ h₂ h₃ h₄ ⟨e₁, e₂, e₃, e₄, e₅⟩
  have e₁ := starRel_lt h₁ e₁
  have e₂ := starRel_lt (Nat.lt_trans h₁ h₂) e₂
  have e₃ := starRel_lt (Nat.lt_trans h₂ (Nat.lt_trans h₃ h₄)) e₃
  have e₄ := starRel_lt h₃ e₄
  have e₅ := starRel_lt h₄ e₅
  simp only [Split] at e₁ e₂ e₃ e₄ e₅
  have h₁ : p.val < q.val := h₁
  have h₂ : q.val < r.val := h₂
  have h₃ : r.val < s.val := h₃
  have h₄ : s.val < t.val := h₄
  omega

/-! ## Counting their edges -/

theorem E_map {α β : Type} (g : α → β) (B : β → β → Bool) (L : List α) :
    E (fun i j => B (g i) (g j)) L = E B (L.map g) := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    simp only [E, List.map_cons, ih, List.countP_map]
    rfl

theorem E_range_succ (B : Nat → Nat → Bool) (hB : ∀ i j, B i j = B j i)
    (n : Nat) : E B (List.range (n + 1)) =
      E B (List.range n) + (List.range n).countP (B n) := by
  rw [List.range_succ, E_perm hB (List.perm_append_comm)]
  simp only [List.singleton_append, E]
  omega

theorem countP_lt (t : Nat) : ∀ m, t ≤ m →
    (List.range m).countP (fun i => decide (i < t)) = t := by
  intro m
  induction m with
  | zero => intro h; have : t = 0 := by omega
            subst this; rfl
  | succ m ih =>
    intro h
    rw [List.range_succ, List.countP_append]
    by_cases htm : t ≤ m
    · have : ¬ m < t := by omega
      simp [ih htm, this]
    · have ht : t = m + 1 := by omega
      subst ht
      have : (List.range m).countP (fun i => decide (i < m + 1)) =
          (List.range m).length := by
        rw [List.countP_eq_length]
        intro x hx
        have := List.mem_range.mp hx
        simp only [decide_eq_true_eq]; omega
      simp [this]

/-- The number of earlier neighbours of vertex `m`. -/
def back (a b m : Nat) : Nat :=
  if m < a then 0 else if m < a + b then (if m = a then a else a + 1)
  else a + b

theorem path_back (a b m : Nat) :
    (List.range m).countP (pathRel a b m) = back a b m := by
  unfold back
  split
  · rw [List.countP_eq_zero]
    intro i hi
    have := List.mem_range.mp hi
    simp only [pathRel_iff]; omega
  split
  · split
    · refine Eq.trans ?_ (countP_lt a m (by omega))
      apply List.countP_congr
      intro i hi
      have := List.mem_range.mp hi
      simp only [pathRel_iff, decide_eq_true_eq]
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [List.range_succ, List.countP_append]
      have h₁ : (List.range k).countP (pathRel a b (k + 1)) =
          (List.range k).countP (fun i => decide (i < a)) := by
        apply List.countP_congr
        intro i hi
        have := List.mem_range.mp hi
        simp only [pathRel_iff, decide_eq_true_eq]; omega
      have h₂ : pathRel a b (k + 1) k = true := by
        rw [pathRel_iff]; omega
      rw [h₁, countP_lt a k (by omega)]
      simp [h₂]
  · refine Eq.trans ?_ (countP_lt (a + b) m (by omega))
    apply List.countP_congr
    intro i hi
    have := List.mem_range.mp hi
    simp only [pathRel_iff, decide_eq_true_eq]; omega

theorem star_back (a b m : Nat) :
    (List.range m).countP (starRel a b m) = back a b m := by
  unfold back
  split
  · rw [List.countP_eq_zero]
    intro i hi
    have := List.mem_range.mp hi
    simp only [starRel_iff]; omega
  split
  · split
    · refine Eq.trans ?_ (countP_lt a m (by omega))
      apply List.countP_congr
      intro i hi
      have := List.mem_range.mp hi
      simp only [starRel_iff, decide_eq_true_eq]; omega
    · refine Eq.trans ?_ (countP_lt (a + 1) m (by omega))
      apply List.countP_congr
      intro i hi
      have := List.mem_range.mp hi
      simp only [starRel_iff, decide_eq_true_eq]; omega
  · refine Eq.trans ?_ (countP_lt (a + b) m (by omega))
    apply List.countP_congr
    intro i hi
    have := List.mem_range.mp hi
    simp only [starRel_iff, decide_eq_true_eq]; omega

theorem total_first (B : Nat → Nat → Bool) (hB : ∀ i j, B i j = B j i)
    (a b : Nat) (h : ∀ m, (List.range m).countP (B m) = back a b m) :
    ∀ m, m ≤ a → E B (List.range m) = 0 := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have : m < a := by omega
    rw [E_range_succ B hB, h, ih (by omega)]
    simp [back, this]

theorem total_middle (B : Nat → Nat → Bool) (hB : ∀ i j, B i j = B j i)
    (a b : Nat) (h : ∀ m, (List.range m).countP (B m) = back a b m) :
    ∀ s, s + 1 ≤ b → E B (List.range (a + (s + 1))) = (s + 1) * a + s := by
  intro s
  induction s with
  | zero =>
    intro hs
    rw [← Nat.add_assoc, E_range_succ B hB, h,
      total_first B hB a b h a (Nat.le_refl a)]
    have : a < a + b := by omega
    simp [back, this]
  | succ s ih =>
    intro hs
    rw [← Nat.add_assoc, E_range_succ B hB, h, ih (by omega)]
    have h₁ : ¬ a + (s + 1) < a := by omega
    have h₂ : a + (s + 1) < a + b := by omega
    have h₃ : ¬ a + (s + 1) = a := by omega
    simp only [back, h₁, h₂, h₃, ite_true, ite_false, Nat.add_mul]
    omega

theorem total_last (B : Nat → Nat → Bool) (hB : ∀ i j, B i j = B j i)
    (a b : Nat) (h : ∀ m, (List.range m).countP (B m) = back a b m)
    (hb : 1 ≤ b) :
    ∀ t, E B (List.range (a + b + t)) = b * a + (b - 1) + t * (a + b) := by
  intro t
  induction t with
  | zero =>
    obtain ⟨s, rfl⟩ : ∃ s, b = s + 1 := ⟨b - 1, by omega⟩
    have := total_middle B hB a (s + 1) h s (by omega)
    simpa using this
  | succ t ih =>
    rw [← Nat.add_assoc, E_range_succ B hB, h, ih]
    have h₁ : ¬ a + b + t < a := by omega
    have h₂ : ¬ a + b + t < a + b := by omega
    simp only [back, h₁, h₂, ite_false, Nat.add_mul]
    omega

/-- The interval sizes `⌊n/3⌋`, `⌊(n+2)/3⌋`, `⌊(n+1)/3⌋` give `f n` edges. -/
theorem total_eq (B : Nat → Nat → Bool) (hB : ∀ i j, B i j = B j i)
    (n : Nat) (h : ∀ m, (List.range m).countP (B m) =
      back (n / 3) ((n + 2) / 3) m) : E B (List.range n) = f n := by
  by_cases h0 : n = 0
  · subst h0; rfl
  have key := total_last B hB (n / 3) ((n + 2) / 3) h (by omega) ((n + 1) / 3)
  have hsum : n / 3 + (n + 2) / 3 + (n + 1) / 3 = n := by omega
  rw [hsum] at key
  rw [key]
  have hk : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 := ⟨n / 3, by omega⟩
  obtain ⟨k, rfl | rfl | rfl⟩ := hk
  · have e₁ : 3 * k / 3 = k := by omega
    have e₂ : (3 * k + 2) / 3 = k := by omega
    have e₃ : (3 * k + 1) / 3 = k := by omega
    have e₄ : (3 * k) ^ 2 = 9 * (k * k) := by
      rw [Nat.pow_two, Nat.mul_mul_mul_comm]
    simp only [e₁, e₂, e₃, f, e₄, Nat.mul_add]
    omega
  · have e₁ : (3 * k + 1) / 3 = k := by omega
    have e₂ : (3 * k + 1 + 2) / 3 = k + 1 := by omega
    have e₃ : (3 * k + 1 + 1) / 3 = k := by omega
    have e₄ : (3 * k + 1) ^ 2 = 9 * (k * k) + 6 * k + 1 := by
      have : 3 * k * (3 * k) = 9 * (k * k) := Nat.mul_mul_mul_comm ..
      simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]; omega
    simp only [e₁, e₂, e₃, f, e₄, Nat.mul_add, Nat.add_mul]
    omega
  · have e₁ : (3 * k + 2) / 3 = k := by omega
    have e₂ : (3 * k + 2 + 2) / 3 = k + 1 := by omega
    have e₃ : (3 * k + 2 + 1) / 3 = k + 1 := by omega
    have e₄ : (3 * k + 2) ^ 2 = 9 * (k * k) + 12 * k + 4 := by
      have : 3 * k * (3 * k) = 9 * (k * k) := Nat.mul_mul_mul_comm ..
      simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]; omega
    simp only [e₁, e₂, e₃, f, e₄, Nat.mul_add, Nat.add_mul]
    omega

theorem finRange_map_val (n : Nat) :
    (List.finRange n).map (fun i => i.val) = List.range n := by
  apply List.ext_getElem <;> simp

theorem pathGraph_edges (n : Nat) :
    (pathGraph n (n / 3) ((n + 2) / 3)).edgeCount = f n := by
  rw [edgeCount_eq]
  show E (fun i j : Fin n => pathRel _ _ i.val j.val) _ = _
  rw [E_map (fun i : Fin n => i.val), finRange_map_val]
  exact total_eq _ (pathRel_symm _ _) n (path_back _ _)

theorem starGraph_edges (n : Nat) :
    (starGraph n (n / 3) ((n + 2) / 3)).edgeCount = f n := by
  rw [edgeCount_eq]
  show E (fun i j : Fin n => starRel _ _ i.val j.val) _ = _
  rw [E_map (fun i : Fin n => i.val), finRange_map_val]
  exact total_eq _ (starRel_symm _ _) n (star_back _ _)

end OrderedC5
