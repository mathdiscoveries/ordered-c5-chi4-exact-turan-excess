/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OrderedC5.Main

@[expose] public section

/-!
# The supporting lemmas, in the form stated in the paper
-/

namespace OrderedC5

variable {n : Nat}

/-- **Path construction.** It contains no `H₁`, for any interval sizes, and for the
balanced split `(⌊n/3⌋, ⌈n/3⌉, ⌊(n + 1)/3⌋)` (middle interval of size `⌈n/3⌉ = ⌊(n + 2)/3⌋`,
written `(n + 2) / 3` in `Nat`) it has `⌊max(0, n² + n - 1)/3⌋` edges
(0 at `n = 0`, `⌊(n² + n - 1)/3⌋` for `n ≥ 1`). -/
theorem path_construction (n : Nat) :
    (∀ a b, ¬ Contains H₁ (pathGraph n a b)) ∧
      (pathGraph n (n / 3) ((n + 2) / 3)).edgeCount = (n ^ 2 + n - 1) / 3 :=
  ⟨fun _ _ => (free_one_iff _).mpr (pathGraph_free n _ _), pathGraph_edges n⟩

/-- **Star construction.** It contains no `H₂`, for any interval sizes, and for the
balanced split `(⌊n/3⌋, ⌈n/3⌉, ⌊(n + 1)/3⌋)` (middle interval of size `⌈n/3⌉ = ⌊(n + 2)/3⌋`,
written `(n + 2) / 3` in `Nat`) it has `⌊max(0, n² + n - 1)/3⌋` edges
(0 at `n = 0`, `⌊(n² + n - 1)/3⌋` for `n ≥ 1`). -/
theorem star_construction (n : Nat) :
    (∀ a b, ¬ Contains H₂ (starGraph n a b)) ∧
      (starGraph n (n / 3) ((n + 2) / 3)).edgeCount = (n ^ 2 + n - 1) / 3 :=
  ⟨fun _ _ => (free_two_iff _).mpr (starGraph_free n _ _), starGraph_edges n⟩

theorem isK4_iff (G : OrderedGraph n) (a b c d : Fin n) :
    IsK4 G a b c d ↔ Clique G.adj (List.finRange n) a b c d := by
  constructor
  · rintro ⟨⟨h₁, h₂, h₃⟩, ⟨e₁, e₂, e₃⟩, e₄, e₅, e₆⟩
    constructor <;> first | assumption | exact List.mem_finRange _
  · intro K
    exact ⟨⟨K.ab, K.bc, K.cd⟩, ⟨K.eab, K.eac, K.ead⟩, K.ebc, K.ebd, K.ecd⟩

/-- **Deletion triangle for `H₁`.** If `G` contains a `K₄` and no `H₁`, then
some `K₄` on `a < b < c < d` is such that no vertex except `c` is adjacent to
all of `a`, `b` and `d`. -/
theorem deletion_triangle_one (G : OrderedGraph n) (h : ¬ Contains H₁ G)
    (hK : ∃ a b c d, IsK4 G a b c d) :
    ∃ a b c d, IsK4 G a b c d ∧ ∀ w, w ≠ c →
      ¬ (G.adj a w = true ∧ G.adj b w = true ∧ G.adj d w = true) := by
  obtain ⟨a, b, c, d, K⟩ := hK
  obtain ⟨a, b, c, d, K, hw⟩ := extreme_one G.adj G.symm G.irrefl
    ((free_one_iff G).mp h) _ _ a b c d rfl ((isK4_iff G a b c d).mp K)
  exact ⟨a, b, c, d, (isK4_iff G a b c d).mpr K,
    fun w => hw w (List.mem_finRange w)⟩

/-- **Deletion triangle for `H₂`.** If `G` contains a `K₄` and no `H₂`, then
some `K₄` on `a < b < c < d` is such that no vertex except `b` is adjacent to
all of `a`, `c` and `d`. -/
theorem deletion_triangle_two (G : OrderedGraph n) (h : ¬ Contains H₂ G)
    (hK : ∃ a b c d, IsK4 G a b c d) :
    ∃ a b c d, IsK4 G a b c d ∧ ∀ w, w ≠ b →
      ¬ (G.adj a w = true ∧ G.adj c w = true ∧ G.adj d w = true) := by
  obtain ⟨a, b, c, d, K⟩ := hK
  obtain ⟨a, b, c, d, K, hw⟩ := extreme_two G.adj G.symm G.irrefl
    ((free_two_iff G).mp h) _ _ a b c d rfl ((isK4_iff G a b c d).mp K)
  exact ⟨a, b, c, d, (isK4_iff G a b c d).mpr K,
    fun w => hw w (List.mem_finRange w)⟩

/-- **Upper bound.** An ordered graph that avoids `H₁`, or avoids `H₂`, has
at most `⌊max(0, n² + n - 1)/3⌋` edges (0 at `n = 0`, `⌊(n² + n - 1)/3⌋` for `n ≥ 1`). -/
theorem upper_bound (G : OrderedGraph n)
    (h : ¬ Contains H₁ G ∨ ¬ Contains H₂ G) :
    G.edgeCount ≤ (n ^ 2 + n - 1) / 3 :=
  h.elim (fun h => upper_one G ((free_one_iff G).mp h))
    (fun h => upper_two G ((free_two_iff G).mp h))

/-- Reversal fixes `H₁` and exchanges `H₂` and `H₂rev`. -/
theorem pattern_reversals :
    H₁.reverse = H₁ ∧ H₂.reverse = H₂rev ∧ H₂rev.reverse = H₂ :=
  ⟨reverse_one, reverse_two, by rw [← reverse_two, reverse_reverse]⟩

/-- For every natural `n`, the reversed balanced star construction avoids `H₂rev`
and has `⌊max(0, n² + n - 1)/3⌋` edges. -/
theorem reversed_star_construction (n : Nat) :
    ¬ Contains H₂rev (starGraph n (n / 3) ((n + 2) / 3)).reverse ∧
      (starGraph n (n / 3) ((n + 2) / 3)).reverse.edgeCount = (n ^ 2 + n - 1) / 3 := by
  constructor
  · intro h
    have hc := contains_reverse h
    rw [pattern_reversals.2.2, reverse_reverse] at hc
    exact (star_construction n).1 _ _ hc
  · rw [edgeCount_reverse]
    exact (star_construction n).2

end OrderedC5
