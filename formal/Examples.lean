import Allocation

/-! Independent two-record controls. Their separating vector is explicit. -/
namespace Summaries

def pair (tie : Bool) : Model Bool Bool Bool where
  ids := [false,true]
  keys := [false,true]
  full i := by cases i <;> simp
  covers i := by cases i <;> simp
  arm i := if tie then i else false
  R i j := tie = true ∨ i = false ∨ j = true
  refl i := by cases i <;> simp
  trans i j k := by grind
  merged i j := by grind
  m _ := 1
  p i k := if i = k then 1 else 0
  positive _ := by grind
  nonneg i k := by split <;> grind
  norm i := by cases i <;> simp [total] <;> grind
  pureRow i j k := by grind

def highFirst (i : Bool) : Rat := if i then 0 else 1

theorem identity (t : Bool) (x) : project (pair t) x = x := by
  funext j
  cases j <;> simp [project, pair, total, W] <;> grind

theorem tieDiff : region (pair true) 1 0 highFirst ∧ ¬region (pair true) 0 1 highFirst := by
  constructor
  · refine ⟨highFirst, ?_, identity true highFirst⟩
    simp only [fit, highFirst, pair]
    grind
  · rintro ⟨v,h,p⟩
    rw [identity] at p
    subst v
    have e := h.2.2.2 false true (by simp [pair]) (by simp [pair])
    simp [highFirst] at e
    grind

theorem columnDiff :
    region (pair false) 0 1 highFirst ∧ ¬region (pair false) 1 0 highFirst := by
  constructor
  · refine ⟨highFirst, ?_, identity false highFirst⟩
    simp only [fit, highFirst, pair]
    grind
  · rintro ⟨v,h,p⟩
    rw [identity] at p
    subst v
    have e := h.2.2.1 false true (by simp [pair]) (by simp [pair])
    simp [highFirst] at e
    grind

/-- The necessity assertion cannot use a common capped sum in place of a raw sum. -/
theorem saturation :
    ¬along (pair false) ∧ region (pair false) 0 1 = region (pair false) 1 1 := by
  constructor
  · intro c
    have h := congrFun (c false true (by simp [pair]) (by simp [pair])) false
    simp [pair] at h
  · funext u
    apply propext
    constructor
    · rintro ⟨v,h,p⟩
      refine ⟨v,?_,p⟩
      simp only [fit, pair] at *
      grind
    · rintro ⟨v,h,p⟩
      refine ⟨v,?_,p⟩
      simp only [fit, pair] at *
      grind

end Summaries
