import Within

/-! A forced coincidence between arms exposes the allowance between curves. -/
namespace Summaries
open Classical
variable {I K A : Type} (D : Model I K A)

private theorem mixLE {x y p q a b k : Rat} (n : 0 ≤ k) (u : k ≤ 1)
    (l : x - y ≤ a) (r : p - q ≤ b) :
    (1-k)*x + k*p - ((1-k)*y + k*q) ≤ (1-k)*a + k*b := by
  have := Rat.mul_le_mul_of_nonneg_left l (show 0 ≤ 1 - k by grind)
  have := Rat.mul_le_mul_of_nonneg_left r n
  grind

theorem acrossSeparation (b e c f : Rat) (hb : 0 ≤ b) (he : 0 ≤ e) (hf : 0 ≤ f)
    (sum : b+e = c+f) (top : b+e ≤ 1) (bc : b < c)
    (i j : I) (r : D.R i j) (t : D.R j i) (a : D.arm i ≠ D.arm j) :
    region D b e ≠ region D c f := by
  obtain ⟨w,hw,pi,nj,align⟩ := crossPrice D i j a
  apply separates D b e c f hb he w hw i j pi nj (c-b) (by grind)
  intro x hx
  let s := b+e
  have bs : s = min 1 (b+e) := by simp only [s, Rat.min_def]; split <;> grind
  obtain ⟨h,box,inc,slack⟩ := decompose D b e s hb he bs x hx
  let z := fun u ↦ h u + if D.arm u = D.arm i then s else 0
  have ep : 0 < e := by grind
  let k := (c-b)/e
  have ke : k * e = c-b := Rat.div_mul_cancel (Rat.ne_of_gt ep)
  have nn : 0 ≤ k := Rat.le_of_mul_le_mul_right (by grind) ep
  have ku : k ≤ 1 := Rat.le_of_mul_le_mul_right (by grind) ep
  let y := fun u ↦ (1-k)*x u + k*z u
  have zb (u) : 0 ≤ z u ∧ z u ≤ 1 := by
    have := box u
    dsimp only [s] at this
    dsimp only [z,s]
    split <;> grind
  have zh (u) : h u ≤ z u ∧ z u ≤ h u + s := by
    dsimp only [z]
    have h0 : 0 ≤ s := by dsimp only [s]; grind
    split <;> grind
  have full (u v) (q : D.R u v) : z u - z v ≤ b + e := by
    have := inc u v q
    have := zh u
    have := zh v
    change z u - z v ≤ s
    grind
  refine ⟨y, ⟨fun u ↦ blend nn ku (hx.1 u) (zb u),?_,?_,?_⟩,?_,?_⟩
  · intro u v q
    have := mixLE nn ku (hx.2.1 u v q) (full u v q)
    dsimp only [y]
    grind
  · intro u v q hsame
    have l : z u - z v ≤ 0 := by
      have := inc u v q
      dsimp only [z]
      rw [hsame]
      grind
    have := mixLE nn ku (hx.2.2.1 u v q hsame) l
    dsimp only [y]
    grind
  · intro u v p q
    have := mixLE nn ku (hx.2.2.2 u v p q) (full u v p)
    dsimp only [y]
    grind
  · intro u
    obtain ⟨p,q⟩ := align u
    obtain ⟨low,high⟩ := slack u
    constructor
    · intro hpos
      have hj : z u = h u + s := by simp only [z, if_pos (p hpos)]
      have := Rat.mul_le_mul_of_nonneg_left high nn
      dsimp only [y]
      rw [hj]
      grind
    · intro hneg
      have hj : z u = h u + 0 := by simp only [z, if_neg (q hneg)]
      have := Rat.mul_le_mul_of_nonneg_left low nn
      dsimp only [y]
      rw [hj]
      grind
  · have eq : h i = h j := by
      have := inc i j r
      have := inc j i t
      grind
    have sign := Rat.mul_le_mul_of_nonneg_left (hx.2.2.2 i j r t) nn
    have hi : z i = h i + s := by simp only [z, if_true]
    have hj : z j = h j + 0 := by simp only [z, if_neg (Ne.symm a)]
    dsimp only [y]
    rw [hi,hj,eq]
    dsimp only [s]
    grind

end Summaries
