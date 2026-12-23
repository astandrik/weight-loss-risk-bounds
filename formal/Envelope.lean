import Totals

/-! Envelope on a preorder, with optional restriction to a single arm. -/
namespace Summaries
open Classical
variable {I K A : Type}

private def peak (v : I → Rat) : List I → Rat
  | [] => 0
  | i :: l => max (v i) (peak v l)

private theorem upper (l : List I) (v : I → Rat) (x : Rat) (nn : 0 ≤ x)
    (le : ∀ i, v i ≤ x) : peak v l ≤ x := by
  induction l with
  | nil => exact nn
  | cons i l ih =>
    have := le i
    simp only [peak, Rat.max_def]
    split <;> assumption

private theorem nnpeak (l : List I) (v : I → Rat) : 0 ≤ peak v l := by
  induction l with
  | nil => exact Rat.le_refl
  | cons i l ih =>
    simp only [peak, Rat.max_def]
    split <;> grind

private theorem term (v : I → Rat) (l : List I) (i : I) (h : i ∈ l) :
    v i ≤ peak v l := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    simp only [List.mem_cons] at h
    simp only [peak, Rat.max_def]
    rcases h with h|h
    · subst i
      split <;> grind
    · have := ih h
      split <;> grind

variable (D : Model I K A)

/-- Fit an ordered lower envelope on all records, interpolating the selected subset
    to within a nonnegative remainder of size s. -/
theorem envelope (P : I → Prop) (v : I → Rat) (s : Rat) (_hs : 0 ≤ s) (us : s ≤ 1)
    (h0 : ∀ i, P i → 0 ≤ v i ∧ v i ≤ 1)
    (h1 : ∀ i j, P i → P j → D.R i j → v i - v j ≤ s) :
    ∃ h : I → Rat, (∀ i, 0 ≤ h i ∧ h i ≤ 1 - s) ∧
        (∀ i j, D.R i j → h i ≤ h j) ∧
        (∀ i, P i → h i ≤ v i ∧ v i ≤ h i + s) := by
  let F := fun j i ↦ if P i ∧ D.R i j then v i - s else 0
  let h := fun j ↦ peak (F j) D.ids
  have term' (i j) (p : P i) (r : D.R i j) : v i - s ≤ h j := by
    have l : F j i ≤ h j := term _ _ i (D.full i)
    simpa only [F, if_pos (And.intro p r)] using l
  refine ⟨h, ?_, ?_, ?_⟩
  · intro j
    refine ⟨nnpeak _ _, upper _ _ _ (by grind) ?_⟩
    intro i
    dsimp [F]
    split
    · rename_i a
      have := h0 i a.1
      grind
    · grind
  · intro i j hij
    apply upper D.ids (F i) (h j) (nnpeak _ _)
    intro k
    dsimp [F]
    split
    · rename_i a
      exact term' k j a.1 (D.trans k i j a.2 hij)
    · exact nnpeak _ _
  · intro j pj
    have := term' j j pj (D.refl j)
    refine ⟨upper D.ids (F j) _ (h0 j pj).1 ?_, by grind⟩
    intro i
    dsimp [F]
    split
    · rename_i a
      have hj := h1 i j a.1 pj a.2
      grind
    · exact (h0 j pj).1

theorem decompose (b e s : Rat) (hb : 0 ≤ b) (he : 0 ≤ e) (eq : s = min 1 (b + e))
    (v : I → Rat) (hv : fit D b e v) :
    ∃ h : I → Rat, (∀ i, 0 ≤ h i ∧ h i ≤ 1 - s) ∧
        (∀ i j, D.R i j → h i ≤ h j) ∧ (∀ i, h i ≤ v i ∧ v i ≤ h i + s) := by
  have bd : 0 ≤ s ∧ s ≤ 1 := by
    simp only [Rat.min_def] at eq
    split at eq <;> grind
  have drop (i j : I) (_ : True) (_ : True) (r : D.R i j) : v i - v j ≤ s := by
    have := hv.2.1 i j r
    have x := hv.1 i
    have y := hv.1 j
    simp only [Rat.min_def] at eq
    split at eq <;> grind
  obtain ⟨h, bounds, inc, rest⟩ :=
    envelope D (fun _ ↦ True) v s bd.1 bd.2 (fun i _ ↦ hv.1 i) drop
  exact ⟨h, bounds, inc, fun i ↦ rest i trivial⟩

end Summaries
