import Init

/-! Compatibility of individual predictions under uncertainty in marker order. -/

namespace Prediction

variable {I A : Type}

/-- Finite sampling of a potentially unbounded arm space A. Values and points are rational. -/
structure Design (I A : Type) where
  a : I → A
  l : I → Rat
  u : I → Rat
  v : I → Rat
  e : Rat
  B : A → A → Rat

/-- A rank representation of finitely many endpoints with a gap of three units.
    We only need lower-lower and lower-upper endpoint gaps. -/
structure Assumptions (q : Design I A) : Prop where
  valid : ∀ i, q.l i ≤ q.u i
  left : ∀ i j, q.l i < q.l j → q.l i + 3 ≤ q.l j
  right : ∀ i j, q.l i < q.u j → q.l i + 3 ≤ q.u j
  zero : ∀ a, q.B a a = 0
  pos : ∀ a c, 0 ≤ q.B a c
  triangle : ∀ a c h, q.B a c ≤ q.B a h + q.B h c
  nonneg : 0 ≤ q.e

def Constraints (q : Design I A) : Prop :=
  (∀ i, 0 ≤ q.v i ∧ q.v i ≤ 1) ∧
  (∀ i j, q.u i ≤ q.l j → q.v i ≤ q.v j + q.B (q.a i) (q.a j) + q.e) ∧
  ∀ i j, q.l i = q.u i → q.l j = q.u j → q.l i = q.l j →
    q.v i ≤ q.v j + q.B (q.a i) (q.a j)

def Realizable (q : Design I A) : Prop :=
  ∃ (x : I → Rat) (g : A → Rat → Rat),
    (∀ i, q.l i ≤ x i ∧ x i ≤ q.u i) ∧
    (∀ i, g (q.a i) (x i) = q.v i) ∧
    (∀ a z, 0 ≤ g a z ∧ g a z ≤ 1) ∧
    (∀ a c z, g a z ≤ g c z + q.B a c) ∧
    ∀ a z t, z ≤ t → g a z ≤ g a t + q.e

/-- The rational rank-grid equivalence for a single stratum. -/
def RowTarget : Prop :=
  ∀ (I A : Type) (q : Design I A) (rows : List I),
    (∀ i, i ∈ rows) → Assumptions q → (Realizable q ↔ Constraints q)

end Prediction
