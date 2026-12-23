import Init

/-! Comparison of linear images of a rational polytope of record values. Each
column is written as a positive mass times a vector normalized to sum to one.
Columns at the same forced location in a single arm are already combined. -/

namespace Summaries

variable {I K A : Type}

def total (l : List I) (f : I → Rat) : Rat := (l.map f).sum

structure Model (I K A : Type) where
  ids : List I
  keys : List K
  full : ∀ i, i ∈ ids
  covers : ∀ k, k ∈ keys
  arm : I → A
  R : I → I → Prop
  refl : ∀ i, R i i
  trans : ∀ i j k, R i j → R j k → R i k
  merged : ∀ i j, R i j → R j i → arm i = arm j → i = j
  m : I → Rat
  p : I → K → Rat
  positive : ∀ i, 0 < m i
  nonneg : ∀ i k, 0 ≤ p i k
  norm : ∀ i, total keys (p i) = 1
  pureRow : ∀ i j k, 0 < p i k → 0 < p j k → arm i = arm j

variable (D : Model I K A)

/-- A normalized column p is the column of actual weights W divided by its mass. -/
def W (k : K) (i : I) : Rat := D.m i * D.p i k

def project (x : I → Rat) (k : K) : Rat := total D.ids fun i ↦ W D k i * x i

/-- Reflexive forced order. Mutual comparison of distinct records denotes a cross-arm tie. -/
def fit (b e : Rat) (x : I → Rat) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
  (∀ i j, D.R i j → x i - x j ≤ b + e) ∧
  (∀ i j, D.R i j → D.arm i = D.arm j → x i - x j ≤ e) ∧
  ∀ i j, D.R i j → D.R j i → x i - x j ≤ b

def region (b e : Rat) (u : K → Rat) : Prop :=
  ∃ x, fit D b e x ∧ project D x = u

def split (s : Rat) (u : K → Rat) : Prop :=
  ∃ h q : I → Rat, (∀ i, 0 ≤ h i ∧ h i ≤ 1 - s) ∧
    (∀ i j, D.R i j → h i ≤ h j) ∧ (∀ i, 0 ≤ q i ∧ q i ≤ s) ∧
    project D (fun i ↦ h i + q i) = u

def across : Prop := ∀ i j, D.R i j → D.R j i → D.arm i = D.arm j

def along : Prop := ∀ i j, D.R i j → D.arm i = D.arm j → D.p i = D.p j

def Criterion : Prop :=
  ∀ {I K A : Type} (D : Model I K A) (b e c f : Rat),
    0 ≤ b → 0 ≤ e → 0 ≤ c → 0 ≤ f → b + e = c + f → b + e ≤ 1 → b ≠ c →
    (region D b e = region D c f ↔ across D ∧ along D)

def Formula : Prop :=
  ∀ {I K A : Type} (D : Model I K A), across D → along D →
    ∀ b e : Rat, 0 ≤ b → 0 ≤ e → region D b e = split D (min 1 (b + e))

end Summaries
