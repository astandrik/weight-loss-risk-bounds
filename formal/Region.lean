import Statement

/-! A finite proof of the exact score-region decomposition at fixed marker values. -/

namespace RiskRegion

variable {A X : Type}

private def bottom (p : Rat) (f : A → Rat) : List A → Rat
  | [] => p
  | x :: l => min (f x) (bottom p f l)

private theorem floorBound (l : List A) (p : Rat) (f : A → Rat) (q : Rat) (le : q ≤ p)
    (hf : ∀ a, q ≤ f a) : q ≤ bottom p f l := by
  induction l with
  | nil => exact le
  | cons a l ih =>
    have u := hf a
    simp only [bottom, Rat.min_def]
    split <;> assumption

private theorem cap (l : List A) (p : Rat) (f : A → Rat) : bottom p f l ≤ p := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    simp only [bottom, Rat.min_def]
    split <;> grind

private theorem member (l : List A) (p : Rat) (f : A → Rat) (a : A) (ha : a ∈ l) :
    bottom p f l ≤ f a := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    simp only [List.mem_cons] at ha
    simp only [bottom, Rat.min_def]
    rcases ha with h|h
    · subst x
      split <;> grind
    · have z := ih h
      split <;> grind

private theorem collapse (al : List A) (all : ∀ a, a ∈ al) (R : X → X → Prop)
    (b e : Rat) (_hb : 0 ≤ b) (hb' : b ≤ 1) (he : 0 ≤ e) (g : A → X → Rat)
    (hg : allowed R b e g) :
    ∃ f : X → Rat, (∀ x, 0 ≤ f x ∧ f x ≤ 1 - b) ∧
    (∀ x y, R x y → f x ≤ f y + min e (1 - b)) ∧
    (∀ a x, 0 ≤ g a x - f x ∧ g a x - f x ≤ b) := by
  obtain ⟨box, share, mono⟩ := hg
  let f := fun x ↦ bottom (1 - b) (fun a ↦ g a x) al
  have flu (x) : 0 ≤ f x ∧ f x ≤ 1 - b :=
    ⟨floorBound al _ _ 0 (by grind) (fun a ↦ (box a x).1), cap al _ _⟩
  have atArm (a x) : f x ≤ g a x := member al _ (fun t ↦ g t x) a (all a)
  refine ⟨f, flu, ?_, ?_⟩
  · intro x y h
    have u := flu x
    have v := flu y
    have lo : f x - e ≤ f y := by
      apply floorBound
      · grind
      · intro a
        have q := atArm a x
        have w := mono a x y h
        grind
    simp only [Rat.min_def]
    split <;> grind
  · intro a x
    have u := atArm a x
    have v := box a x
    have lo : g a x - b ≤ f x := by
      apply floorBound
      · grind
      · intro t
        have z := share a t x
        grind
    grind

private theorem envelope (xs : List X) (full : ∀ x, x ∈ xs) (R : X → X → Prop)
    (refl : ∀ x, R x x) (trans : ∀ x y z, R x y → R y z → R x z)
    (c r : Rat) (_hr : 0 ≤ r) (hc : r ≤ c) (f : X → Rat)
    (box : ∀ x, 0 ≤ f x ∧ f x ≤ c) (mono : ∀ x y, R x y → f x ≤ f y + r) :
    ∃ h : X → Rat, (∀ x, 0 ≤ h x ∧ h x ≤ c - r) ∧
    (∀ x y, R x y → h x ≤ h y) ∧ (∀ x, 0 ≤ f x - h x ∧ f x - h x ≤ r) := by
  classical
  -- Suffix minimum clipped at the available ceiling. This avoids a supremum construction.
  let F := fun x y ↦ if R x y then f y else c - r
  let h := fun x ↦ bottom (c - r) (F x) xs
  have ltu (x) : h x ≤ c - r := cap xs _ _
  have edge (x y) (hxy : R x y) : h x ≤ f y := by
    have k : h x ≤ F x y := member xs _ (F x) y (full y)
    simpa only [F, if_pos hxy] using k
  refine ⟨h, ?_, ?_, ?_⟩
  · intro x
    refine ⟨?_, ltu x⟩
    apply floorBound
    · grind
    · intro a
      have ha := box a
      simp only [F]
      split <;> grind
  · intro x y hxy
    apply floorBound
    · exact ltu x
    · intro z
      simp only [F]
      split
      · next hyz => exact edge x z (trans x y z hxy hyz)
      · exact ltu x
  · intro x
    have p := box x
    have q := edge x x (refl x)
    have k : f x - r ≤ h x := by
      apply floorBound
      · grind
      · intro y
        simp only [F]
        split
        · next hxy =>
          have z := mono x y hxy
          grind
        · grind
    grind

/-- The projected region equals the sum of a scaled order region, the unrestricted
    image of a box and a box of group offsets. -/
theorem region : Target := by
  intro A X as_ xs all full M R refl trans b e hb hu he p
  have bounds : 0 ≤ min e (1 - b) ∧ min e (1 - b) ≤ 1 - b := by
    simp only [Rat.min_def]
    split <;> grind
  constructor
  · rintro ⟨g, good, hp⟩
    obtain ⟨f, box, mono, diff⟩ := collapse as_ all R b e hb hu he g good
    obtain ⟨h, hbox, hmono, qbox⟩ :=
      envelope xs full R refl trans _ _ bounds.1 bounds.2 f box mono
    let q := fun x ↦ f x - h x
    let c := fun a ↦ M.E a (fun x ↦ g a x - f x)
    refine ⟨h, q, c, hbox, hmono, qbox, fun a ↦ M.interval a _ _ (diff a), ?_⟩
    intro a
    dsimp only [c, q]
    rw [hp a, ← M.add, ← M.add]
    congr 1
    funext i
    grind
  · rintro ⟨h, q, c, hbox, hmono, qbox, cbox, eq⟩
    refine ⟨fun a x ↦ h x + q x + c a, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro a x
      have u := hbox x
      have v := qbox x
      have w := cbox a
      grind
    · intro a d x
      have u := cbox a
      have v := cbox d
      grind
    · intro a x y hxy
      have m := hmono x y hxy
      have u := qbox x
      have v := qbox y
      grind
    · intro a
      rw [eq a, M.add a (fun x ↦ h x + q x) (fun _ ↦ c a), M.add a h q, M.constant]

end RiskRegion
