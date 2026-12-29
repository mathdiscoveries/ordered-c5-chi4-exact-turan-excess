/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

@[expose] public section

/-!
# Ordered graphs, ordered containment and the ordered Turán number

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

end OrderedC5
