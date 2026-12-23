import Envelope
import Prices

/-! A witness within a single arm can be used at any arm allowance. -/
namespace Summaries
open Classical
variable {I K A : Type} (D : Model I K A)

private theorem extend (cross : across D) (P : I → Prop) (c f : Rat) (hc : 0 ≤ c)
    (hf : 0 ≤ f) (top : f ≤ 1) (v : I → Rat)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (drop : ∀ i j, P i → P j → D.R i j → v i - v j ≤ f) :
    ∃ y, fit D c f y ∧ ∀ i, P i → y i = v i := by
  obtain ⟨h,hh,inc,link⟩ := envelope D P v f hf top (fun i _ ↦ hv i) drop
  let y := fun i ↦ if P i then v i else h i
  have hb (i) : h i ≤ y i ∧ y i ≤ h i + f := by
    by_cases hi : P i
    · simpa only [y, if_pos hi] using link i hi
    · simp only [y, if_neg hi]
      grind
  have mon (i j) (r : D.R i j) : y i - y j ≤ f := by
    have := hb i
    have := hb j
    have := inc i j r
    grind
  refine ⟨y, ⟨?_,?_,fun i j r _ ↦ mon i j r,?_⟩,fun i hi ↦ if_pos hi⟩
  · intro i
    have := hh i
    have := hb i
    grind
  · intro i j r
    have := mon i j r
    grind
  · intro i j r t
    have := D.merged i j r t (cross i j r t)
    subst j
    grind

theorem blend {k u v : Rat} (h0 : 0 ≤ k) (h1 : k ≤ 1)
    (x : 0 ≤ u ∧ u ≤ 1) (y : 0 ≤ v ∧ v ≤ 1) :
    0 ≤ (1-k)*u + k*v ∧ (1-k)*u + k*v ≤ 1 := by
  have p : 0 ≤ 1 - k := by grind
  have := Rat.mul_nonneg p x.1
  have := Rat.mul_nonneg h0 y.1
  have := Rat.mul_le_mul_of_nonneg_left x.2 p
  have := Rat.mul_le_mul_of_nonneg_left y.2 h0
  grind

theorem withinSeparation (b e c f : Rat) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hc : 0 ≤ c) (l : e < f) (top : f ≤ 1) (cross : across D)
    (i j : I) (r : D.R i j) (a : D.arm i = D.arm j) (diff : D.p i ≠ D.p j) :
    region D b e ≠ region D c f := by
  obtain ⟨w,hw,pi,nj,other⟩ := withinPrice D i j a diff
  let k := f-e
  have h0 : 0 < k := by dsimp [k]; grind
  have h1 : k ≤ 1 := by dsimp [k]; grind
  apply separates D b e c f hb he w hw i j pi nj (k*(1-e))
    (Rat.mul_pos h0 (by grind))
  intro x hx
  let z := fun n ↦ if 0 < w n then (1 : Rat) else 0
  let v := fun n ↦ (1-k)*x n+k*z n
  let P := fun n ↦ D.arm n = D.arm i
  have zbox (n) : 0 ≤ z n ∧ z n ≤ 1 := by dsimp [z]; split <;> grind
  have box (n) : 0 ≤ v n ∧ v n ≤ 1 := blend (Rat.le_of_lt h0) h1 (hx.1 n) (zbox n)
  have dom (u t : I) (p : P u) (q : P t) (h : D.R u t) : v u - v t ≤ f := by
    have rel : D.arm u = D.arm t := Eq.trans p (Eq.symm q)
    have le := hx.2.2.1 u t h rel
    have left := Rat.mul_le_mul_of_nonneg_left le (show 0 ≤ 1-k by grind)
    have right := Rat.mul_le_mul_of_nonneg_left
      (show z u - z t ≤ 1 by have := zbox u; have := zbox t; grind) (Rat.le_of_lt h0)
    have := Rat.mul_nonneg (Rat.le_of_lt h0) he
    have ek : e + k = f := by dsimp [k]; grind
    dsimp only [v]
    grind
  obtain ⟨y,hy,keep⟩ := extend D cross P c f hc (by grind) top v box dom
  refine ⟨y,hy,?_,?_⟩
  · intro n
    by_cases hn : P n
    · rw [keep n hn]
      have := Rat.mul_le_mul_of_nonneg_left (hx.1 n).2 (Rat.le_of_lt h0)
      have := Rat.mul_nonneg (Rat.le_of_lt h0) (hx.1 n).1
      dsimp [v, z]
      split <;> grind
    · have : w n = 0 := other n hn
      grind
  · rw [keep i rfl,keep j a.symm]
    have l0 := hx.2.2.1 i j r a
    have := Rat.mul_le_mul_of_nonneg_left l0 (Rat.le_of_lt h0)
    have no : ¬ 0 < w j := by grind
    simp only [v, z, if_pos pi, if_neg no]
    grind

end Summaries
