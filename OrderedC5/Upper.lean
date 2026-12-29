/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OrderedC5.Defs

@[expose] public section

/-!
# Edge counts over vertex lists and the deletion induction
-/

namespace OrderedC5

/-- Edges among the vertices of a list, counted at their earlier endpoint. -/
def E {α : Type} (A : α → α → Bool) : List α → Nat
  | [] => 0
  | v :: L => L.countP (A v) + E A L

section lists

variable {α : Type} {A : α → α → Bool}

theorem E_perm (hs : ∀ i j, A i j = A j i) {L M : List α} (h : L.Perm M) :
    E A L = E A M := by
  induction h with
  | nil => rfl
  | cons x p ih => simp only [E, ih, p.countP_eq]
  | swap x y l =>
    simp only [E, List.countP_cons, hs y x]
    omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem E_le_choose (L : List α) : 2 * E A L + L.length ≤ L.length * L.length := by
  induction L with
  | nil => simp [E]
  | cons v L ih =>
    have := List.countP_le_length (p := A v) (l := L)
    simp only [E, List.length_cons, Nat.add_mul, Nat.mul_add]
    omega

theorem countP_two (p q : α → Bool) (W : List α)
    (h : ∀ w ∈ W, ¬ (p w = true ∧ q w = true)) :
    W.countP p + W.countP q ≤ W.length := by
  induction W with
  | nil => simp
  | cons w W ih =>
    have h₁ := h w (by simp)
    have h₂ := ih fun x hx => h x (by simp [hx])
    simp only [List.countP_cons, List.length_cons]
    cases hp : p w <;> cases hq : q w <;> simp_all <;> omega

theorem countP_three (p q r : α → Bool) (W : List α)
    (h : ∀ w ∈ W, ¬ (p w = true ∧ q w = true ∧ r w = true)) :
    W.countP p + W.countP q + W.countP r ≤ 2 * W.length := by
  induction W with
  | nil => simp
  | cons w W ih =>
    have h₁ := h w (by simp)
    have h₂ := ih fun x hx => h x (by simp [hx])
    simp only [List.countP_cons, List.length_cons]
    cases hp : p w <;> cases hq : q w <;> cases hr : r w <;>
      simp_all <;> omega

/-- Deleting the two ends of an edge with no common neighbour. -/
theorem delete_two (a b : α) (W : List α)
    (h : ∀ w ∈ W, ¬ (A a w = true ∧ A b w = true)) :
    E A (a :: b :: W) ≤ E A W + W.length + 1 := by
  have := countP_two (A a) (A b) W h
  simp only [E, List.countP_cons]
  split <;> omega

/-- Deleting a triangle with no common neighbour. -/
theorem delete_three (a b c : α) (W : List α)
    (h : ∀ w ∈ W, ¬ (A a w = true ∧ A b w = true ∧ A c w = true)) :
    E A (a :: b :: c :: W) ≤ E A W + 2 * W.length + 3 := by
  have := countP_three (A a) (A b) (A c) W h
  simp only [E, List.countP_cons]
  repeat' split
  all_goals omega

/-- Deleting a triangle whose only possible common neighbour is `d`. -/
theorem delete_three_of_clique (a b c d : α) (W : List α)
    (h : ∀ w ∈ W, ¬ (A a w = true ∧ A b w = true ∧ A c w = true)) :
    E A (a :: b :: c :: d :: W) ≤ E A (d :: W) + 2 * W.length + 6 := by
  have := countP_three (A a) (A b) (A c) W h
  simp only [E, List.countP_cons]
  repeat' split
  all_goals omega

end lists

/-- The extremal function. -/
def f (n : Nat) : Nat := (n ^ 2 + n - 1) / 3

theorem f_step_two (m : Nat) (hm : 1 ≤ m) : f m + m + 1 ≤ f (m + 2) := by
  have h : (m + 2) ^ 2 = m ^ 2 + 4 * m + 4 := by
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]; omega
  simp only [f, h]
  omega

theorem f_step_three (m : Nat) (hm : 1 ≤ m) : f (m + 3) = f m + 2 * m + 4 := by
  have h : (m + 3) ^ 2 = m ^ 2 + 6 * m + 9 := by
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]; omega
  simp only [f, h]
  omega

theorem f_small (e : Nat) (n : Nat) (hn : n ≤ 4) (h : 2 * e + n ≤ n * n) :
    e ≤ f n := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [f] <;> omega

variable {n : Nat}

/-- Four vertices in increasing order, from the list `V`, pairwise adjacent. -/
structure Clique (A : Fin n → Fin n → Bool) (V : List (Fin n))
    (a b c d : Fin n) : Prop where
  ma : a ∈ V
  mb : b ∈ V
  mc : c ∈ V
  md : d ∈ V
  ab : a < b
  bc : b < c
  cd : c < d
  eab : A a b = true
  eac : A a c = true
  ead : A a d = true
  ebc : A b c = true
  ebd : A b d = true
  ecd : A c d = true

/-- Four distinct vertices `p, q, r, s` of `V` such that every common neighbor
of `p, q, r` in `V` equals `s`. The callers obtain these vertices from a clique. -/
def GoodTriangle (A : Fin n → Fin n → Bool) (V : List (Fin n)) : Prop :=
  ∃ p q r s : Fin n, p ∈ V ∧ q ∈ V ∧ r ∈ V ∧ s ∈ V ∧
    p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
    ∀ w ∈ V, w ≠ s → ¬ (A p w = true ∧ A q w = true ∧ A r w = true)

theorem perm_of_mem {α : Type} [DecidableEq α] {V : List α} {a : α}
    (h : a ∈ V) : ∃ W, V.Perm (a :: W) ∧ ∀ w ∈ W, w ∈ V :=
  ⟨V.erase a, List.perm_cons_erase h, fun _ hw => List.mem_of_mem_erase hw⟩

/-- Four pairwise adjacent vertices of `V` form a clique once sorted. -/
theorem clique_of_four {A : Fin n → Fin n → Bool} {V : List (Fin n)}
    (hs : ∀ i j, A i j = A j i) (hi : ∀ i, A i i = false) {x y z w : Fin n}
    (mx : x ∈ V) (my : y ∈ V) (mz : z ∈ V) (mw : w ∈ V)
    (exy : A x y = true) (exz : A x z = true) (exw : A x w = true)
    (eyz : A y z = true) (eyw : A y w = true) (ezw : A z w = true) :
    ∃ a b c d, Clique A V a b c d := by
  have ne : ∀ {u v}, A u v = true → u < v ∨ v < u := by
    intro u v h
    have : u ≠ v := by rintro rfl; rw [hi] at h; exact Bool.noConfusion h
    omega
  have exy' := (hs y x).trans exy
  have exz' := (hs z x).trans exz
  have exw' := (hs w x).trans exw
  have eyz' := (hs z y).trans eyz
  have eyw' := (hs w y).trans eyw
  have ezw' := (hs w z).trans ezw
  rcases ne exy with h₁ | h₁ <;> rcases ne eyz with h₂ | h₂ <;>
    rcases ne ezw with h₃ | h₃ <;> rcases ne exz with h₄ | h₄ <;>
    rcases ne eyw with h₅ | h₅ <;> rcases ne exw with h₆ | h₆ <;>
    first
    | (exfalso; omega)
    | (refine ⟨x, y, z, w, ?_⟩; constructor <;> assumption)
    | (refine ⟨x, y, w, z, ?_⟩; constructor <;> assumption)
    | (refine ⟨x, z, y, w, ?_⟩; constructor <;> assumption)
    | (refine ⟨x, z, w, y, ?_⟩; constructor <;> assumption)
    | (refine ⟨x, w, y, z, ?_⟩; constructor <;> assumption)
    | (refine ⟨x, w, z, y, ?_⟩; constructor <;> assumption)
    | (refine ⟨y, x, z, w, ?_⟩; constructor <;> assumption)
    | (refine ⟨y, x, w, z, ?_⟩; constructor <;> assumption)
    | (refine ⟨y, z, x, w, ?_⟩; constructor <;> assumption)
    | (refine ⟨y, z, w, x, ?_⟩; constructor <;> assumption)
    | (refine ⟨y, w, x, z, ?_⟩; constructor <;> assumption)
    | (refine ⟨y, w, z, x, ?_⟩; constructor <;> assumption)
    | (refine ⟨z, x, y, w, ?_⟩; constructor <;> assumption)
    | (refine ⟨z, x, w, y, ?_⟩; constructor <;> assumption)
    | (refine ⟨z, y, x, w, ?_⟩; constructor <;> assumption)
    | (refine ⟨z, y, w, x, ?_⟩; constructor <;> assumption)
    | (refine ⟨z, w, x, y, ?_⟩; constructor <;> assumption)
    | (refine ⟨z, w, y, x, ?_⟩; constructor <;> assumption)
    | (refine ⟨w, x, y, z, ?_⟩; constructor <;> assumption)
    | (refine ⟨w, x, z, y, ?_⟩; constructor <;> assumption)
    | (refine ⟨w, y, x, z, ?_⟩; constructor <;> assumption)
    | (refine ⟨w, y, z, x, ?_⟩; constructor <;> assumption)
    | (refine ⟨w, z, x, y, ?_⟩; constructor <;> assumption)
    | (refine ⟨w, z, y, x, ?_⟩; constructor <;> assumption)

/-- For a symmetric loopless relation, if every vertex list spanning a
four-clique has a good triangle, then every list `V` without repetitions
satisfies `E A V ≤ f V.length`. -/
theorem deletion_bound (A : Fin n → Fin n → Bool)
    (hs : ∀ i j, A i j = A j i) (hi : ∀ i, A i i = false)
    (hgood : ∀ V : List (Fin n), (∃ a b c d, Clique A V a b c d) →
      GoodTriangle A V) :
    ∀ (m : Nat) (V : List (Fin n)), V.length = m → V.Nodup →
      E A V ≤ f m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro V hlen hnd
  by_cases hm : m ≤ 4
  · have := E_le_choose (A := A) V
    rw [hlen] at this
    exact f_small _ m hm this
  by_cases hK : ∃ a b c d, Clique A V a b c d
  · obtain ⟨p, q, r, s, mp, mq, mr, ms, pq, pr, ps, qr, qs, rs, hw⟩ :=
      hgood V hK
    obtain ⟨W₁, P₁, -⟩ := perm_of_mem mp
    have mq' : q ∈ W₁ := by
      have := P₁.mem_iff.mp mq; simp only [List.mem_cons] at this
      rcases this with h | h
      · exact absurd h.symm pq
      · exact h
    obtain ⟨W₂, P₂, -⟩ := perm_of_mem mq'
    have P₂' := P₁.trans (P₂.cons p)
    have mr' : r ∈ W₂ := by
      have := P₂'.mem_iff.mp mr; simp only [List.mem_cons] at this
      rcases this with h | h | h
      · exact absurd h.symm pr
      · exact absurd h.symm qr
      · exact h
    obtain ⟨W₃, P₃, -⟩ := perm_of_mem mr'
    have P₃' := P₂'.trans ((P₃.cons q).cons p)
    have ms' : s ∈ W₃ := by
      have := P₃'.mem_iff.mp ms; simp only [List.mem_cons] at this
      rcases this with h | h | h | h
      · exact absurd h.symm ps
      · exact absurd h.symm qs
      · exact absurd h.symm rs
      · exact h
    obtain ⟨W, P₄, -⟩ := perm_of_mem ms'
    have P := P₃'.trans (((P₄.cons r).cons q).cons p)
    have nd := P.nodup_iff.mp hnd
    have hl := P.length_eq
    simp only [List.length_cons] at hl
    have hbad : ∀ w ∈ W, ¬ (A p w = true ∧ A q w = true ∧ A r w = true) := by
      intro w hwW
      refine hw w (P.mem_iff.mpr (by simp [hwW])) ?_
      rintro rfl
      simp only [List.nodup_cons, List.mem_cons] at nd
      exact nd.2.2.2.1 hwW
    have nd' : (s :: W).Nodup := by
      simp only [List.nodup_cons] at nd ⊢
      exact nd.2.2.2
    have h₁ := delete_three_of_clique (A := A) p q r s W hbad
    have h₂ := ih (W.length + 1) (by omega) (s :: W) (by simp) nd'
    have h₃ := f_step_three (W.length + 1) (by omega)
    rw [E_perm hs P]
    have : m = W.length + 1 + 3 := by omega
    subst this
    omega
  by_cases hT : ∃ a b c, a ∈ V ∧ b ∈ V ∧ c ∈ V ∧
      A a b = true ∧ A a c = true ∧ A b c = true
  · obtain ⟨a, b, c, ma, mb, mc, eab, eac, ebc⟩ := hT
    have ne : ∀ {x y}, A x y = true → x ≠ y := by
      rintro x y h rfl; rw [hi] at h; exact Bool.noConfusion h
    obtain ⟨W₁, P₁, -⟩ := perm_of_mem ma
    have mb' : b ∈ W₁ := by
      have := P₁.mem_iff.mp mb; simp only [List.mem_cons] at this
      rcases this with h | h
      · exact absurd h.symm (ne eab)
      · exact h
    obtain ⟨W₂, P₂, -⟩ := perm_of_mem mb'
    have P₂' := P₁.trans (P₂.cons a)
    have mc' : c ∈ W₂ := by
      have := P₂'.mem_iff.mp mc; simp only [List.mem_cons] at this
      rcases this with h | h | h
      · exact absurd h.symm (ne eac)
      · exact absurd h.symm (ne ebc)
      · exact h
    obtain ⟨W, P₃, -⟩ := perm_of_mem mc'
    have P := P₂'.trans ((P₃.cons b).cons a)
    have nd := P.nodup_iff.mp hnd
    have hl := P.length_eq
    simp only [List.length_cons] at hl
    have hbad : ∀ w ∈ W, ¬ (A a w = true ∧ A b w = true ∧ A c w = true) := by
      rintro w hwW ⟨h₁, h₂, h₃⟩
      exact hK (clique_of_four hs hi ma mb mc (P.mem_iff.mpr (by simp [hwW]))
        eab eac h₁ ebc h₂ h₃)
    have nd' : W.Nodup := by
      simp only [List.nodup_cons] at nd
      exact nd.2.2.2
    have h₁ := delete_three (A := A) a b c W hbad
    have h₂ := ih W.length (by omega) W rfl nd'
    have h₃ := f_step_three W.length (by omega)
    rw [E_perm hs P]
    have : m = W.length + 3 := by omega
    subst this
    omega
  by_cases hE : ∃ a b, a ∈ V ∧ b ∈ V ∧ A a b = true
  · obtain ⟨a, b, ma, mb, eab⟩ := hE
    have hab : a ≠ b := by
      rintro rfl; rw [hi] at eab; exact Bool.noConfusion eab
    obtain ⟨W₁, P₁, -⟩ := perm_of_mem ma
    have mb' : b ∈ W₁ := by
      have := P₁.mem_iff.mp mb; simp only [List.mem_cons] at this
      rcases this with h | h
      · exact absurd h.symm hab
      · exact h
    obtain ⟨W, P₂, -⟩ := perm_of_mem mb'
    have P := P₁.trans (P₂.cons a)
    have nd := P.nodup_iff.mp hnd
    have hl := P.length_eq
    simp only [List.length_cons] at hl
    have hbad : ∀ w ∈ W, ¬ (A a w = true ∧ A b w = true) := by
      rintro w hwW ⟨h₁, h₂⟩
      exact hT ⟨a, b, w, ma, mb, P.mem_iff.mpr (by simp [hwW]), eab, h₁, h₂⟩
    have nd' : W.Nodup := by
      simp only [List.nodup_cons] at nd
      exact nd.2.2
    have h₁ := delete_two (A := A) a b W hbad
    have h₂ := ih W.length (by omega) W rfl nd'
    have h₃ := f_step_two W.length (by omega)
    rw [E_perm hs P]
    have : m = W.length + 2 := by omega
    subst this
    omega
  · have : E A V = 0 := by
      have key : ∀ L : List (Fin n), (∀ x ∈ L, x ∈ V) → E A L = 0 := by
        intro L
        induction L with
        | nil => intro _; rfl
        | cons v L ihL =>
          intro hL
          have h₀ := ihL fun x hx => hL x (by simp [hx])
          have h₁ : L.countP (A v) = 0 := by
            rw [List.countP_eq_zero]
            intro w hw hvw
            exact hE ⟨v, w, hL v (by simp), hL w (by simp [hw]), hvw⟩
          simp only [E, h₀, h₁]
      exact key V fun _ h => h
    omega

end OrderedC5
