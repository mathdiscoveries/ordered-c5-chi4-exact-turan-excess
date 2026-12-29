/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

@[expose] public section

/-!
# Ordered 5-cycles of interval chromatic number 4: statements

Vertices of an ordered graph on `n` vertices are the elements of `Fin n` with
their usual order. The paper uses labels `1, ..., n`; here they are shifted to
`0, ..., n - 1`.
-/

namespace OrderedC5

/-- A simple graph on the linearly ordered vertex set `Fin n`. -/
structure OrderedGraph (n : Nat) where
  /-- Adjacency, as a Boolean relation. -/
  adj : Fin n → Fin n → Bool
  /-- Adjacency is symmetric. -/
  symm : ∀ i j, adj i j = adj j i
  /-- There are no loops. -/
  irrefl : ∀ i, adj i i = false

/-- The number of edges: pairs `i < j` with `i` adjacent to `j`. -/
def OrderedGraph.edgeCount {n : Nat} (G : OrderedGraph n) : Nat :=
  ((List.finRange n).map fun i =>
    (List.finRange n).countP fun j => decide (i < j) && G.adj i j).sum

/-- `G` contains `H` as an ordered subgraph: some strictly increasing map of
the vertices sends every edge of `H` to an edge of `G`. -/
def Contains {k n : Nat} (H : OrderedGraph k) (G : OrderedGraph n) : Prop :=
  ∃ φ : Fin k → Fin n, (∀ i j, i < j → φ i < φ j) ∧
    ∀ i j, H.adj i j = true → G.adj (φ i) (φ j) = true

/-- `m` is the largest number of edges of an ordered graph on `n` vertices
that does not contain `H`. -/
def IsOrderedTuranNumber {k : Nat} (n : Nat) (H : OrderedGraph k) (m : Nat) :
    Prop :=
  (∃ G : OrderedGraph n, ¬ Contains H G ∧ G.edgeCount = m) ∧
    ∀ G : OrderedGraph n, ¬ Contains H G → G.edgeCount ≤ m

/-- A partition into at most `r` consecutive independent intervals, written as
a weakly increasing proper colouring with `r` colours. -/
def IntervalColorable {k : Nat} (H : OrderedGraph k) (r : Nat) : Prop :=
  ∃ c : Fin k → Fin r, (∀ i j, i ≤ j → c i ≤ c j) ∧
    ∀ i j, H.adj i j = true → c i ≠ c j

/-- `r` is the interval chromatic number of `H`. -/
def IsIntervalChromaticNumber {k : Nat} (H : OrderedGraph k) (r : Nat) :
    Prop :=
  IntervalColorable H r ∧ ∀ s, s < r → ¬ IntervalColorable H s

/-- `H` is a 5-cycle: its vertices can be listed as `σ 0, ..., σ 4` so that
the edges are exactly the cyclically consecutive pairs. -/
def IsFiveCycle (H : OrderedGraph 5) : Prop :=
  ∃ σ : Fin 5 → Fin 5, (∀ i j, σ i = σ j → i = j) ∧
    ∀ i j, H.adj (σ i) (σ j) = true ↔ (j = i + 1 ∨ i = j + 1)

/-- Two distinct vertices of `Fin n` are adjacent exactly when the list
contains their pair in either order. -/
def ofEdges (n : Nat) (L : List (Fin n × Fin n)) : OrderedGraph n where
  adj i j := decide (i ≠ j ∧ ((i, j) ∈ L ∨ (j, i) ∈ L))
  symm _ _ := decide_eq_decide.mpr
    ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  irrefl _ := decide_eq_false fun h => h.1 rfl

/-- Remove the edge `ab`. -/
def OrderedGraph.deleteEdge {n : Nat} (G : OrderedGraph n) (a b : Fin n) :
    OrderedGraph n where
  adj i j := G.adj i j && !decide ((i = a ∧ j = b) ∨ (i = b ∧ j = a))
  symm i j := congr (congrArg and (G.symm i j)) (congrArg not
    (decide_eq_decide.mpr
      ⟨fun h => h.symm.imp And.symm And.symm,
        fun h => h.symm.imp And.symm And.symm⟩))
  irrefl i := (congrArg (fun x => x && _) (G.irrefl i)).trans
    (Bool.false_and _)

/-- The order-reversal of an ordered graph. -/
def OrderedGraph.reverse {n : Nat} (G : OrderedGraph n) : OrderedGraph n where
  adj i j := G.adj i.rev j.rev
  symm _ _ := G.symm _ _
  irrefl _ := G.irrefl _

/-- The pattern with edges 12, 13, 24, 35, 45 in the labels of the paper. -/
def H₁ : OrderedGraph 5 := ofEdges 5 [(0, 1), (0, 2), (1, 3), (2, 4), (3, 4)]

/-- The pattern with edges 12, 13, 25, 34, 45 in the labels of the paper. -/
def H₂ : OrderedGraph 5 := ofEdges 5 [(0, 1), (0, 2), (1, 4), (2, 3), (3, 4)]

/-- The pattern with edges 12, 14, 23, 35, 45 in the labels of the paper. -/
def H₂rev : OrderedGraph 5 :=
  ofEdges 5 [(0, 1), (0, 3), (1, 2), (2, 4), (3, 4)]

/-- The three patterns are 5-cycles and are pairwise distinct. -/
theorem patterns_are_five_cycles :
    (IsFiveCycle H₁ ∧ IsFiveCycle H₂ ∧ IsFiveCycle H₂rev) ∧
      H₁ ≠ H₂ ∧ H₁ ≠ H₂rev ∧ H₂ ≠ H₂rev := by
  sorry

/-- An ordered 5-cycle has interval chromatic number 4 exactly when it is one
of the three patterns. -/
theorem interval_chromatic_four_iff (H : OrderedGraph 5)
    (hH : IsFiveCycle H) :
    IsIntervalChromaticNumber H 4 ↔ H = H₁ ∨ H = H₂ ∨ H = H₂rev := by
  sorry

/-- Every ordered 5-cycle of interval chromatic number 4 has an edge whose
removal lowers the interval chromatic number to 3. -/
theorem interval_color_critical (H : OrderedGraph 5) (hH : IsFiveCycle H)
    (h4 : IsIntervalChromaticNumber H 4) :
    ∃ a b : Fin 5, H.adj a b = true ∧
      IsIntervalChromaticNumber (H.deleteEdge a b) 3 := by
  sorry

/-- The exact ordered Turán number of every ordered 5-cycle of interval
chromatic number 4, for every number of vertices. -/
theorem ordered_turan_number (n : Nat) (H : OrderedGraph 5)
    (hH : IsFiveCycle H) (h4 : IsIntervalChromaticNumber H 4) :
    IsOrderedTuranNumber n H ((n ^ 2 + n - 1) / 3) := by
  sorry

/-- For every `n : Nat`, `⌊max(0, n² + n - 1)/3⌋ = ⌊n²/3⌋ + ⌊max(0, n - 1)/3⌋` (0 at `n = 0`, excess `⌊(n - 1)/3⌋` over `⌊n²/3⌋` for `n ≥ 1`). -/
theorem excess_formula (n : Nat) :
    (n ^ 2 + n - 1) / 3 = n ^ 2 / 3 + (n - 1) / 3 := by
  sorry

/-- Directed cross-interval relation: `i` lies in an earlier interval than `j` among `[0, a)`, `[a, a + b)`, and `[a + b, ∞)`. -/
def Split (a b i j : Nat) : Prop :=
  (i < a ∧ a ≤ j) ∨ (i < a + b ∧ a + b ≤ j)

instance instDecidableSplit (a b i j : Nat) : Decidable (Split a b i j) :=
  inferInstanceAs (Decidable ((i < a ∧ a ≤ j) ∨ (i < a + b ∧ a + b ≤ j)))

/-- Complete tripartite plus the path of consecutive pairs of the middle
interval. -/
def pathRel (a b i j : Nat) : Bool :=
  decide (Split a b i j ∨ Split a b j i ∨
    (a ≤ i ∧ j = i + 1 ∧ j < a + b) ∨ (a ≤ j ∧ i = j + 1 ∧ i < a + b))

/-- Complete tripartite plus the star at the first vertex of the middle
interval. -/
def starRel (a b i j : Nat) : Bool :=
  decide (Split a b i j ∨ Split a b j i ∨
    (i = a ∧ a < j ∧ j < a + b) ∨ (j = a ∧ a < i ∧ i < a + b))

/-- The path construction on `n` vertices. -/
def pathGraph (n a b : Nat) : OrderedGraph n where
  adj i j := pathRel a b i j
  symm _ _ := decide_eq_decide.mpr
    ⟨fun h => h.elim (fun x => Or.inr (Or.inl x)) fun h => h.elim Or.inl
      fun h => h.elim (fun x => Or.inr (Or.inr (Or.inr x)))
        fun x => Or.inr (Or.inr (Or.inl x)),
     fun h => h.elim (fun x => Or.inr (Or.inl x)) fun h => h.elim Or.inl
      fun h => h.elim (fun x => Or.inr (Or.inr (Or.inr x)))
        fun x => Or.inr (Or.inr (Or.inl x))⟩
  irrefl _ := decide_eq_false fun h => h.elim
    (fun (s : (_ < a ∧ a ≤ _) ∨ (_ < a + b ∧ a + b ≤ _)) => s.elim
      (fun x => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le x.1 x.2))
      fun x => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le x.1 x.2))
    fun h => h.elim
      (fun (s : (_ < a ∧ a ≤ _) ∨ (_ < a + b ∧ a + b ≤ _)) => s.elim
        (fun x => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le x.1 x.2))
        fun x => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le x.1 x.2))
      fun h => h.elim (fun x => Nat.succ_ne_self _ x.2.1.symm)
        fun x => Nat.succ_ne_self _ x.2.1.symm

/-- The star construction on `n` vertices. -/
def starGraph (n a b : Nat) : OrderedGraph n where
  adj i j := starRel a b i j
  symm _ _ := decide_eq_decide.mpr
    ⟨fun h => h.elim (fun x => Or.inr (Or.inl x)) fun h => h.elim Or.inl
      fun h => h.elim (fun x => Or.inr (Or.inr (Or.inr x)))
        fun x => Or.inr (Or.inr (Or.inl x)),
     fun h => h.elim (fun x => Or.inr (Or.inl x)) fun h => h.elim Or.inl
      fun h => h.elim (fun x => Or.inr (Or.inr (Or.inr x)))
        fun x => Or.inr (Or.inr (Or.inl x))⟩
  irrefl _ := decide_eq_false fun h => h.elim
    (fun (s : (_ < a ∧ a ≤ _) ∨ (_ < a + b ∧ a + b ≤ _)) => s.elim
      (fun x => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le x.1 x.2))
      fun x => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le x.1 x.2))
    fun h => h.elim
      (fun (s : (_ < a ∧ a ≤ _) ∨ (_ < a + b ∧ a + b ≤ _)) => s.elim
        (fun x => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le x.1 x.2))
        fun x => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le x.1 x.2))
      fun h => h.elim (fun x => Nat.ne_of_lt x.2.1 x.1.symm)
        fun x => Nat.ne_of_lt x.2.1 x.1.symm

/-- The vertices `a < b < c < d` are pairwise adjacent in `G`. -/
def IsK4 {n : Nat} (G : OrderedGraph n) (a b c d : Fin n) : Prop :=
  (a < b ∧ b < c ∧ c < d) ∧
    (G.adj a b = true ∧ G.adj a c = true ∧ G.adj a d = true) ∧
    G.adj b c = true ∧ G.adj b d = true ∧ G.adj c d = true

/-- **Path construction.** It contains no `H₁`, for any interval sizes, and for the
balanced split `(⌊n/3⌋, ⌈n/3⌉, ⌊(n + 1)/3⌋)` (middle interval of size `⌈n/3⌉ = ⌊(n + 2)/3⌋`,
written `(n + 2) / 3` in `Nat`) it has `⌊max(0, n² + n - 1)/3⌋` edges
(0 at `n = 0`, `⌊(n² + n - 1)/3⌋` for `n ≥ 1`). -/
theorem path_construction (n : Nat) :
    (∀ a b, ¬ Contains H₁ (pathGraph n a b)) ∧
      (pathGraph n (n / 3) ((n + 2) / 3)).edgeCount = (n ^ 2 + n - 1) / 3 := by
  sorry

/-- **Star construction.** It contains no `H₂`, for any interval sizes, and for the
balanced split `(⌊n/3⌋, ⌈n/3⌉, ⌊(n + 1)/3⌋)` (middle interval of size `⌈n/3⌉ = ⌊(n + 2)/3⌋`,
written `(n + 2) / 3` in `Nat`) it has `⌊max(0, n² + n - 1)/3⌋` edges
(0 at `n = 0`, `⌊(n² + n - 1)/3⌋` for `n ≥ 1`). -/
theorem star_construction (n : Nat) :
    (∀ a b, ¬ Contains H₂ (starGraph n a b)) ∧
      (starGraph n (n / 3) ((n + 2) / 3)).edgeCount = (n ^ 2 + n - 1) / 3 := by
  sorry

/-- **Deletion triangle for `H₁`.** If `G` contains a `K₄` and no `H₁`, then
some `K₄` on `a < b < c < d` is such that no vertex except `c` is adjacent to
all of `a`, `b` and `d`. -/
theorem deletion_triangle_one {n : Nat} (G : OrderedGraph n)
    (h : ¬ Contains H₁ G) (hK : ∃ a b c d, IsK4 G a b c d) :
    ∃ a b c d, IsK4 G a b c d ∧ ∀ w, w ≠ c →
      ¬ (G.adj a w = true ∧ G.adj b w = true ∧ G.adj d w = true) := by
  sorry

/-- **Deletion triangle for `H₂`.** If `G` contains a `K₄` and no `H₂`, then
some `K₄` on `a < b < c < d` is such that no vertex except `b` is adjacent to
all of `a`, `c` and `d`. -/
theorem deletion_triangle_two {n : Nat} (G : OrderedGraph n)
    (h : ¬ Contains H₂ G) (hK : ∃ a b c d, IsK4 G a b c d) :
    ∃ a b c d, IsK4 G a b c d ∧ ∀ w, w ≠ b →
      ¬ (G.adj a w = true ∧ G.adj c w = true ∧ G.adj d w = true) := by
  sorry

/-- **Upper bound.** An ordered graph that avoids `H₁`, or avoids `H₂`, has
at most `⌊max(0, n² + n - 1)/3⌋` edges (0 at `n = 0`, `⌊(n² + n - 1)/3⌋` for `n ≥ 1`). -/
theorem upper_bound {n : Nat} (G : OrderedGraph n)
    (h : ¬ Contains H₁ G ∨ ¬ Contains H₂ G) :
    G.edgeCount ≤ (n ^ 2 + n - 1) / 3 := by
  sorry

/-- Reversing the pattern does not change the ordered Turán number. -/
theorem turan_reverse {n k m : Nat} {H : OrderedGraph k}
    (h : IsOrderedTuranNumber n H m) :
    IsOrderedTuranNumber n H.reverse m := by
  sorry

/-- Deleting edge 12 from `H₁` in the paper’s labels gives interval chromatic number 3. -/
theorem critical_one :
    IsIntervalChromaticNumber (H₁.deleteEdge 0 1) 3 := by
  sorry

/-- Deleting edge 34 from `H₂` in the paper’s labels gives interval chromatic number 3. -/
theorem critical_two :
    IsIntervalChromaticNumber (H₂.deleteEdge 2 3) 3 := by
  sorry

/-- Deleting edge 23 from `H₂rev` in the paper’s labels gives interval chromatic number 3. -/
theorem critical_two_rev :
    IsIntervalChromaticNumber (H₂rev.deleteEdge 1 2) 3 := by
  sorry

/-- Reversal fixes `H₁` and exchanges `H₂` and `H₂rev`. -/
theorem pattern_reversals :
    H₁.reverse = H₁ ∧ H₂.reverse = H₂rev ∧ H₂rev.reverse = H₂ := by
  sorry

/-- For every natural `n`, the reversed balanced star construction avoids `H₂rev`
and has `⌊max(0, n² + n - 1)/3⌋` edges. -/
theorem reversed_star_construction (n : Nat) :
    ¬ Contains H₂rev (starGraph n (n / 3) ((n + 2) / 3)).reverse ∧
      (starGraph n (n / 3) ((n + 2) / 3)).reverse.edgeCount = (n ^ 2 + n - 1) / 3 := by
  sorry

end OrderedC5
