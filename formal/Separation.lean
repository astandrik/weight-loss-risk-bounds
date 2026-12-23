import Totals

/-! A strictly improving direction for an exposed pair separates the two images.
    The proof uses a uniform improvement, with no real compactness assumption. -/
namespace Summaries

variable {I K A : Type} (D : Model I K A)

def value (w v : I → Rat) := total D.ids (fun i ↦ w i * v i)

def visible (w : I → Rat) : Prop :=
  ∀ x y, project D x = project D y → value D w x = value D w y

def gains (w x y : I → Rat) : Prop :=
  ∀ i, (0 < w i → x i ≤ y i) ∧ (w i < 0 → y i ≤ x i)

private theorem earned {w x y : I → Rat} (h : gains w x y) (i : I) :
    w i * (y i - x i) ≤ value D w y - value D w x := by
  have good (j) : 0 ≤ w j * (y j - x j) := by
    obtain ⟨a,b⟩ := h j
    by_cases neg : w j < 0
    · have t := Rat.mul_nonneg (show 0 ≤ -w j by grind)
        (show 0 ≤ x j - y j by grind)
      grind
    · by_cases pos : 0 < w j
      · apply Rat.mul_nonneg <;> grind
      · have : w j = 0 := by grind
        rw [this, Rat.zero_mul]
        exact Rat.le_refl
  have hle := tsummand good i (D.full i)
  have sub (a b c : Rat) : a * (b - c) = a * b - a * c := by grind
  simp only [sub, tsub, value] at hle ⊢
  exact hle

private theorem turns (m δ : Rat) (pos : 0 < δ) : ∃ n : Nat, m < (n : Rat) * δ := by
  let a := (m / δ).ceil
  have hle : m / δ ≤ (a : Rat) := Rat.le_ceil
  have nn : (a : Rat) ≤ ((a.toNat : Int) : Rat) :=
    Rat.intCast_le_intCast.mpr (Int.self_le_toNat a)
  rw [Rat.intCast_natCast] at nn
  refine ⟨a.toNat+1, (Rat.div_lt_iff pos).mp ?_⟩
  rw [Rat.natCast_add]
  change m / δ < (a.toNat : Rat) + 1
  grind

theorem separates (b e c f : Rat) (hb : 0 ≤ b) (he : 0 ≤ e)
    (w : I → Rat) (hw : visible D w) (i j : I) (pi : 0 < w i) (nj : w j < 0)
    (r : Rat) (pos : 0 < r)
    (step : ∀ x, fit D b e x → ∃ y, fit D c f y ∧ gains w x y ∧
      r ≤ (y i - x i) + (x j - y j)) : region D b e ≠ region D c f := by
  intro eq
  let δ := min (w i * (r / 2)) ((-w j) * (r / 2))
  have hr : 0 < r / 2 := by grind
  have hp : 0 < δ := by
    have a := Rat.mul_pos pi hr
    have z := Rat.mul_pos (show 0 < -w j by grind) hr
    simp only [δ, Rat.min_def]
    split <;> grind
  have grow (n : Nat) : ∃ x, fit D b e x ∧ (n : Rat) * δ ≤ value D w x := by
    induction n with
    | zero =>
      refine ⟨fun _ ↦ 0, ?_, ?_⟩
      · unfold fit
        grind
      · change (0 : Rat) * δ ≤ _
        simp only [value, Rat.mul_zero, Rat.zero_mul, tzero]
        exact Rat.le_refl
    | succ n ih =>
      obtain ⟨x,hx,hv⟩ := ih
      obtain ⟨y,hy,g,t⟩ := step x hx
      have pc : region D c f (project D y) := ⟨y,hy,rfl⟩
      rw [← eq] at pc
      obtain ⟨z,hz,heq⟩ := pc
      refine ⟨z,hz,?_⟩
      have bound : δ ≤ value D w y - value D w x := by
        by_cases u : r/2 ≤ y i - x i
        · have a := Rat.mul_le_mul_of_nonneg_left u (Rat.le_of_lt pi)
          have d := earned D g i
          simp only [δ, Rat.min_def]
          split <;> grind
        · have a := Rat.mul_le_mul_of_nonneg_left (show r/2 ≤ x j - y j by grind)
            (show 0 ≤ -w j by grind)
          have d := earned D g j
          simp only [δ, Rat.min_def]
          split <;> grind
      rw [hw z y heq, Rat.natCast_add]
      change ((n : Rat) + 1) * δ ≤ value D w y
      grind
  obtain ⟨n,hn⟩ := turns (total D.ids (fun k ↦ max (w k) 0)) δ hp
  obtain ⟨x,hx,hv⟩ := grow n
  have upper (k) : w k * x k ≤ max (w k) 0 := by
    obtain ⟨a,z⟩ := hx.1 k
    simp only [Rat.max_def]
    split
    · rename_i h
      have := Rat.mul_le_mul_of_nonneg_right h a
      grind
    · have := Rat.mul_le_mul_of_nonneg_left z (show 0 ≤ w k by grind)
      grind
  have top : value D w x ≤ _ := tle D.ids upper
  grind

end Summaries
