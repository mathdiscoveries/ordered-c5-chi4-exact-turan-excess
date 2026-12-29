/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OrderedC5.Upper

@[expose] public section

/-!
# The extremal cliques: a triangle with no further common neighbour
-/

namespace OrderedC5

variable {n : Nat}

/-- No five increasing vertices carry the edges of `H₁`. -/
def FreeOne (A : Fin n → Fin n → Bool) : Prop :=
  ∀ p q r s t : Fin n, p < q → q < r → r < s → s < t →
    ¬ (A p q = true ∧ A p r = true ∧ A q s = true ∧ A r t = true ∧
      A s t = true)

/-- No five increasing vertices carry the edges of `H₂`. -/
def FreeTwo (A : Fin n → Fin n → Bool) : Prop :=
  ∀ p q r s t : Fin n, p < q → q < r → r < s → s < t →
    ¬ (A p q = true ∧ A p r = true ∧ A q t = true ∧ A r s = true ∧
      A s t = true)

/-- In an `H₁`-free graph, search for a four-clique in `V` whose first, second and fourth
vertices have only the third as a common neighbour in `V`. Each recursive step
decreases the second vertex or keeps it fixed and increases the last. -/
theorem extreme_one (A : Fin n → Fin n → Bool) (hs : ∀ i j, A i j = A j i)
    (hi : ∀ i, A i i = false) (hA : FreeOne A) (V : List (Fin n)) :
    ∀ (m : Nat) (a b c d : Fin n), b.val * (n + 1) + (n - d.val) = m →
      Clique A V a b c d → ∃ a b c d, Clique A V a b c d ∧ ∀ w ∈ V, w ≠ c →
        ¬ (A a w = true ∧ A b w = true ∧ A d w = true) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro a b c d hm K
  by_cases hw : ∃ w ∈ V, w ≠ c ∧ A a w = true ∧ A b w = true ∧ A d w = true
  · obtain ⟨w, mw, hwc, haw, hbw, hdw⟩ := hw
    have wa := (hs w a).trans haw
    have wb := (hs w b).trans hbw
    have wd := (hs w d).trans hdw
    have ne : ∀ {u}, A u w = true → u < w ∨ w < u := by
      intro u h
      have : u ≠ w := by rintro rfl; rw [hi] at h; exact Bool.noConfusion h
      omega
    have hdn := d.isLt
    have hwn := w.isLt
    rcases ne haw with h₁ | h₁
    · rcases ne hbw with h₂ | h₂
      · rcases ne hdw with h₃ | h₃
        · refine ih _ ?_ a b d w rfl
            ⟨K.ma, K.mb, K.md, mw, K.ab, ?_, h₃, K.eab, K.ead, haw, K.ebd,
              hbw, hdw⟩
          · omega
          · have := K.bc; have := K.cd; omega
        · exfalso
          have hc : w < c ∨ c < w := by omega
          rcases hc with hc | hc
          · exact hA a b w c d K.ab h₂ hc K.cd ⟨K.eab, haw, K.ebc, wd, K.ecd⟩
          · exact hA a b c w d K.ab K.bc hc h₃ ⟨K.eab, K.eac, hbw, K.ecd, wd⟩
      · refine ih _ ?_ a w b d rfl
          ⟨K.ma, mw, K.mb, K.md, h₁, h₂, ?_, haw, K.eab, K.ead, wb, wd,
            K.ebd⟩
        · have : (w.val + 1) * (n + 1) ≤ b.val * (n + 1) :=
            Nat.mul_le_mul_right _ h₂
          rw [Nat.add_mul] at this
          omega
        · have := K.bc; have := K.cd; omega
    · exfalso
      exact hA w a b c d h₁ K.ab K.bc K.cd ⟨wa, wb, K.eac, K.ebd, K.ecd⟩
  · exact ⟨a, b, c, d, K, fun w mw hwc h => hw ⟨w, mw, hwc, h⟩⟩

/-- The first, second and fourth vertices of that clique form a good
triangle. -/
theorem good_one (A : Fin n → Fin n → Bool) (hs : ∀ i j, A i j = A j i)
    (hi : ∀ i, A i i = false) (hA : FreeOne A) (V : List (Fin n))
    (h : ∃ a b c d, Clique A V a b c d) : GoodTriangle A V := by
  obtain ⟨a, b, c, d, K⟩ := h
  obtain ⟨a, b, c, d, K, hw⟩ := extreme_one A hs hi hA V _ a b c d rfl K
  have h₁ := K.ab; have h₂ := K.bc; have h₃ := K.cd
  exact ⟨a, b, d, c, K.ma, K.mb, K.md, K.mc, by omega, by omega, by omega,
    by omega, by omega, by omega, hw⟩

/-- In an `H₂`-free graph, search for a four-clique in `V` whose first, third and fourth
vertices have only the second as a common neighbour in `V`. Each recursive step
increases the span of the clique. -/
theorem extreme_two (A : Fin n → Fin n → Bool) (hs : ∀ i j, A i j = A j i)
    (hi : ∀ i, A i i = false) (hA : FreeTwo A) (V : List (Fin n)) :
    ∀ (m : Nat) (a b c d : Fin n), a.val + (n - d.val) = m →
      Clique A V a b c d → ∃ a b c d, Clique A V a b c d ∧ ∀ w ∈ V, w ≠ b →
        ¬ (A a w = true ∧ A c w = true ∧ A d w = true) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro a b c d hm K
  by_cases hw : ∃ w ∈ V, w ≠ b ∧ A a w = true ∧ A c w = true ∧ A d w = true
  · obtain ⟨w, mw, hwb, haw, hcw, hdw⟩ := hw
    have wa := (hs w a).trans haw
    have wc := (hs w c).trans hcw
    have wd := (hs w d).trans hdw
    have ne : ∀ {u}, A u w = true → u < w ∨ w < u := by
      intro u h
      have : u ≠ w := by rintro rfl; rw [hi] at h; exact Bool.noConfusion h
      omega
    have hdn := d.isLt
    have hwn := w.isLt
    have h₄ := K.ab; have h₅ := K.bc
    rcases ne haw with h₁ | h₁
    · rcases ne hdw with h₃ | h₃
      · refine ih _ ?_ a c d w rfl
          ⟨K.ma, K.mc, K.md, mw, ?_, K.cd, h₃, K.eac, K.ead, haw, K.ecd,
            hcw, hdw⟩
        · omega
        · omega
      · exfalso
        have hb : w < b ∨ b < w := by omega
        rcases hb with hb | hb
        · exact hA a w b c d h₁ hb K.bc K.cd ⟨haw, K.eab, wd, K.ebc, K.ecd⟩
        · rcases ne hcw with hc | hc
          · exact hA a b c w d K.ab K.bc hc h₃ ⟨K.eab, K.eac, K.ebd, hcw, wd⟩
          · exact hA a b w c d K.ab hb hc K.cd ⟨K.eab, haw, K.ebd, wc, K.ecd⟩
    · refine ih _ ?_ w a c d rfl
        ⟨mw, K.ma, K.mc, K.md, h₁, ?_, K.cd, wa, wc, wd, K.eac, K.ead,
          K.ecd⟩
      · omega
      · omega
  · exact ⟨a, b, c, d, K, fun w mw hwc h => hw ⟨w, mw, hwc, h⟩⟩

/-- The first, third and fourth vertices of that clique form a good
triangle. -/
theorem good_two (A : Fin n → Fin n → Bool) (hs : ∀ i j, A i j = A j i)
    (hi : ∀ i, A i i = false) (hA : FreeTwo A) (V : List (Fin n))
    (h : ∃ a b c d, Clique A V a b c d) : GoodTriangle A V := by
  obtain ⟨a, b, c, d, K⟩ := h
  obtain ⟨a, b, c, d, K, hw⟩ := extreme_two A hs hi hA V _ a b c d rfl K
  have h₁ := K.ab; have h₂ := K.bc; have h₃ := K.cd
  exact ⟨a, c, d, b, K.ma, K.mc, K.md, K.mb, by omega, by omega, by omega,
    by omega, by omega, by omega, hw⟩

/-! ## From graphs to vertex lists -/

theorem E_eq_sum (A : Fin n → Fin n → Bool) (L : List (Fin n))
    (hL : L.Pairwise (· < ·)) :
    E A L = (L.map fun i => L.countP fun j => decide (i < j) && A i j).sum := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    rw [List.pairwise_cons] at hL
    have h₁ : (L.countP fun j => decide (v < j) && A v j) = L.countP (A v) := by
      apply List.countP_congr
      intro j hj
      simp [hL.1 j hj]
    have h₂ : (L.map fun i => (v :: L).countP fun j => decide (i < j) && A i j)
        = L.map fun i => L.countP fun j => decide (i < j) && A i j := by
      apply List.map_congr_left
      intro i hi
      have : ¬ i < v := by have := hL.1 i hi; omega
      simp [this]
    simp only [E, List.map_cons, List.sum_cons, h₂, ← ih hL.2]
    simp [h₁]

theorem edgeCount_eq (G : OrderedGraph n) :
    G.edgeCount = E G.adj (List.finRange n) :=
  (E_eq_sum _ _ (List.pairwise_lt_finRange n)).symm

theorem edgeCount_le (G : OrderedGraph n)
    (h : ∀ V : List (Fin n), (∃ a b c d, Clique G.adj V a b c d) →
      GoodTriangle G.adj V) : G.edgeCount ≤ f n := by
  rw [edgeCount_eq]
  exact deletion_bound G.adj G.symm G.irrefl h n _ (List.length_finRange)
    (List.nodup_finRange n)

theorem upper_one (G : OrderedGraph n) (h : FreeOne G.adj) :
    G.edgeCount ≤ f n :=
  edgeCount_le G fun V => good_one G.adj G.symm G.irrefl h V

theorem upper_two (G : OrderedGraph n) (h : FreeTwo G.adj) :
    G.edgeCount ≤ f n :=
  edgeCount_le G fun V => good_two G.adj G.symm G.irrefl h V

end OrderedC5
