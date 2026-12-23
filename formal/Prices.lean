import Separation

/-! Two row prices suffice to expose any nonproportional pair. -/
namespace Summaries

variable {I K A : Type} (D : Model I K A)

theorem wp (i : I) (k : K) : 0 < W D k i ↔ 0 < D.p i k :=
  Rat.mul_pos_iff_of_pos_left (D.positive i)

theorem wn (i : I) (k : K) : 0 ≤ W D k i :=
  Rat.mul_nonneg (Rat.le_of_lt (D.positive i)) (D.nonneg i k)

theorem elsewhere {i j : I} (k : K) (hi : 0 < D.p i k)
    (h : D.arm j ≠ D.arm i) : W D k j = 0 := by
  have z : ¬ 0 < W D k j := fun p ↦ h (D.pureRow j i k ((wp D j k).mp p) hi)
  have := wn D j k
  grind

def price (k l : K) (a b : Rat) (i : I) := a * W D k i - b * W D l i

theorem observable (k l : K) (a b : Rat) : visible D (price D k l a b) := by
  have decomp (v) : value D (price D k l a b) v =
      a * project D v k - b * project D v l := by
    unfold value project
    rw [← tmul, ← tmul, ← tsub]
    apply teq
    intro i
    unfold price
    grind
  intro x y eq
  rw [decomp, decomp, eq]

private theorem rev (i j : I) (h : D.p i ≠ D.p j) : ∃ k, D.p j k < D.p i k := by
  apply Classical.byContradiction
  intro bad
  have le (k) : 0 ≤ D.p j k - D.p i k := by
    have hn : ¬ D.p j k < D.p i k := fun p ↦ bad ⟨k,p⟩
    grind
  apply h
  funext k
  have := tsummand le k (D.covers k)
  rw [tsub, D.norm, D.norm] at this
  have := le k
  grind

private theorem determinant {a b c d : Rat} (hb : 0 ≤ b)
    (cd : c < d) (ba : b < a) (hd : 0 < d) : b * c < a * d := by
  have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt cd) hb
  have := Rat.mul_lt_mul_of_pos_right ba hd
  grind

theorem withinPrice (i j : I) (arm : D.arm i = D.arm j) (diff : D.p i ≠ D.p j) :
    ∃ w, visible D w ∧ 0 < w i ∧ w j < 0 ∧ ∀ n, D.arm n ≠ D.arm i → w n = 0 := by
  obtain ⟨k,hk⟩ := rev D i j diff
  obtain ⟨l,hl⟩ := rev D j i (Ne.symm diff)
  have x := D.nonneg i l
  have y := D.nonneg j k
  have pik : 0 < D.p i k := by grind
  have pjl : 0 < D.p j l := by grind
  have det := determinant y hl hk pjl
  let a := D.p i l + D.p j l
  let b := D.p i k + D.p j k
  refine ⟨price D k l a b,observable D k l a b,?_,?_,?_⟩
  · have pos := Rat.mul_pos (D.positive i)
      (show 0 < D.p i k * D.p j l - D.p j k * D.p i l by grind)
    dsimp [price, W, a, b]
    grind
  · have pos := Rat.mul_pos (D.positive j)
      (show 0 < D.p i k * D.p j l - D.p j k * D.p i l by grind)
    dsimp [price, W, a, b]
    grind
  · intro n hn
    have hn' : D.arm n ≠ D.arm j := by rw [← arm]; exact hn
    unfold price
    rw [elsewhere D k pik hn, elsewhere D l pjl hn']
    grind

theorem crossPrice (i j : I) (h : D.arm i ≠ D.arm j) :
    ∃ w, visible D w ∧ 0 < w i ∧ w j < 0 ∧
    ∀ n, (0 < w n → D.arm n = D.arm i) ∧ (w n < 0 → D.arm n ≠ D.arm i) := by
  obtain ⟨k,pk⟩ := column D i
  obtain ⟨l,pl⟩ := column D j
  refine ⟨price D k l 1 1,observable D k l 1 1,?_,?_,?_⟩
  · have := (wp D i k).mpr pk
    unfold price
    rw [elsewhere D l pl h]
    grind
  · have := (wp D j l).mpr pl
    unfold price
    rw [elsewhere D k pk (Ne.symm h)]
    grind
  · intro n
    have := wn D n k
    have := wn D n l
    unfold price
    constructor
    · intro p
      exact D.pureRow n i k ((wp D n k).mp (by grind)) pk
    · intro p q
      have hi := D.pureRow n j l ((wp D n l).mp (by grind)) pl
      exact h (q.symm.trans hi)

end Summaries
