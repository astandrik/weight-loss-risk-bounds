import Design

namespace Summaries

variable {I K A : Type}

theorem tzero (l : List I) : total l (fun _ ↦ 0) = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [total] at * <;> grind

theorem tadd (l : List I) (x y : I → Rat) :
    total l (fun i ↦ x i + y i) = total l x + total l y := by
  induction l with
  | nil => change (0 : Rat) = 0 + 0; grind
  | cons i l ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    grind

theorem tsub (l : List I) (x y : I → Rat) :
    total l (fun i ↦ x i - y i) = total l x - total l y := by
  induction l with
  | nil => change (0 : Rat) = 0 - 0; grind
  | cons i l ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    grind

theorem tmul (l : List I) (x : I → Rat) (a : Rat) :
    total l (fun i ↦ a * x i) = a * total l x := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [ih, Rat.mul_add]

theorem tmul' (l : List I) (x : I → Rat) (a : Rat) :
    total l (fun i ↦ x i * a) = total l x * a := by
  simp only [Rat.mul_comm _ a, tmul]

theorem teq (l : List I) {x y : I → Rat} (h : ∀ i, x i = y i) : total l x = total l y := by
  rw [funext h]

theorem tle (l : List I) {x y : I → Rat} (h : ∀ i, x i ≤ y i) : total l x ≤ total l y := by
  induction l with
  | nil => exact Rat.le_refl
  | cons i l ih =>
    have hi := h i
    simp only [total, List.map_cons, List.sum_cons] at *
    grind

theorem tnn (l : List I) {f : I → Rat} (h : ∀ i, 0 ≤ f i) : 0 ≤ total l f := by
  rw [← tzero l]
  exact tle l h

theorem tsummand {l : List I} {x : I → Rat} (h : ∀ i, 0 ≤ x i) (i : I) (hi : i ∈ l) :
    x i ≤ total l x := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    simp only [List.mem_cons] at hi
    have a := h j
    have b := tnn l h
    rcases hi with h' | h'
    · subst i
      simp only [total, List.map_cons, List.sum_cons] at *
      grind
    · have d := ih h'
      simp only [total, List.map_cons, List.sum_cons] at *
      grind

theorem swap (l : List I) (k : List K) (f : I → K → Rat) :
    total l (fun i ↦ total k (f i)) = total k (fun a ↦ total l (fun i ↦ f i a)) := by
  induction l with
  | nil =>
    change 0 = total k (fun _ ↦ 0)
    exact (tzero k).symm
  | cons i l ih =>
    change total k (f i) + total l (fun j ↦ total k (f j)) =
      total k (fun a ↦ f i a + total l (fun j ↦ f j a))
    rw [tadd, ih]

variable (D : Model I K A)

theorem mass (x : I → Rat) :
    total D.keys (project D x) = total D.ids (fun i ↦ D.m i * x i) := by
  unfold project W
  rw [swap D.keys D.ids (fun k i ↦ D.m i * D.p i k * x i)]
  apply teq
  intro i
  rw [tmul' D.keys (fun k ↦ D.m i * D.p i k) (x i), tmul, D.norm]
  simp

theorem column (i : I) : ∃ k, 0 < D.p i k := by
  apply Classical.byContradiction
  intro h
  have a : ∀ k, D.p i k = 0 := by
    intro k
    have b := D.nonneg i k
    have d : ¬ 0 < D.p i k := fun lt ↦ h ⟨k,lt⟩
    grind
  have := D.norm i
  rw [funext a, tzero] at this
  contradiction

theorem project_add (x y : I → Rat) (k : K) :
    project D (fun i ↦ x i + y i) k = project D x k + project D y k := by
  simp only [project, Rat.mul_add, tadd]

end Summaries
