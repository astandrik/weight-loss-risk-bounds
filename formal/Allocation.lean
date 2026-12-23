import Across
import Pooling

/-! Agreement for any two different allocations of one positive raw total ≤ 1. -/
namespace Summaries

variable {I K A : Type} (D : Model I K A)

private theorem necessary (b e c f : Rat) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hc : 0 ≤ c) (hf : 0 ≤ f) (sum : b+e = c+f) (top : b+e ≤ 1) (bc : b < c)
    (eq : region D b e = region D c f) : across D ∧ along D := by
  have cross : across D := by
    intro i j r t
    apply Classical.byContradiction
    intro diff
    exact acrossSeparation D b e c f hb he hf sum top bc i j r t diff eq
  refine ⟨cross,?_⟩
  intro i j r a
  apply Classical.byContradiction
  intro diff
  exact withinSeparation D c f b e hc hf hb (by grind) (by grind) cross i j r a diff eq.symm

theorem criterion : Criterion := by
  intro I K A D b e c f hb he hc hf sum top diff
  constructor
  · intro eq
    by_cases h : b < c
    · exact necessary D b e c f hb he hc hf sum top h eq
    · exact necessary D c f b e hc hf hb he sum.symm (by grind) (by grind) eq.symm
  · rintro ⟨p,q⟩
    rw [formula D p q b e hb he, formula D p q c f hc hf, sum]

end Summaries
