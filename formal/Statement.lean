import Init

/-! Attainable mean predictions on a finite, exactly measured ordered support.
    The averaging operator is an explicit hypothesis. No statistical model is assumed. -/

namespace RiskRegion

variable {A X : Type}

/-- Only these three properties of a normalized nonnegative averaging operator are used. -/
structure Means (A X : Type) where
  E : A → (X → Rat) → Rat
  add : ∀ a f g, E a (fun x ↦ f x + g x) = E a f + E a g
  constant : ∀ a c, E a (fun _ ↦ c) = c
  interval : ∀ a f b, (∀ x, 0 ≤ f x ∧ f x ≤ b) → 0 ≤ E a f ∧ E a f ≤ b

def allowed (R : X → X → Prop) (b e : Rat) (g : A → X → Rat) : Prop :=
  (∀ a x, 0 ≤ g a x ∧ g a x ≤ 1) ∧
  (∀ a c x, g a x ≤ g c x + b) ∧
  (∀ a x y, R x y → g a x ≤ g a y + e)

def achievable (M : Means A X) (R : X → X → Prop) (b e : Rat) (p : A → Rat) : Prop :=
  ∃ g, allowed R b e g ∧ ∀ a, p a = M.E a (g a)

def parts (M : Means A X) (R : X → X → Prop) (b e : Rat) (p : A → Rat) : Prop :=
  ∃ h q : X → Rat, ∃ c : A → Rat,
    (∀ x, 0 ≤ h x ∧ h x ≤ 1 - b - min e (1 - b)) ∧
    (∀ x y, R x y → h x ≤ h y) ∧
    (∀ x, 0 ≤ q x ∧ q x ≤ min e (1 - b)) ∧
    (∀ a, 0 ≤ c a ∧ c a ≤ b) ∧
    ∀ a, p a = M.E a h + M.E a q + c a

/-- No density, ordering of the arms, fixed number of arms, or common outcome is required. -/
def Target : Prop :=
  ∀ (A X : Type) (as_ : List A) (xs : List X),
    (∀ a, a ∈ as_) → (∀ x, x ∈ xs) →
    ∀ (M : Means A X) (R : X → X → Prop),
    (∀ x, R x x) → (∀ x y z, R x y → R y z → R x z) →
    ∀ (b e : Rat), 0 ≤ b → b ≤ 1 → 0 ≤ e →
    ∀ p, achievable M R b e p ↔ parts M R b e p

end RiskRegion
