import Envelope

/-! The compressed projection preserves every row of the original matrix.
    Positive masses may differ even when the normalized columns coincide. -/
namespace Summaries
open Classical

variable {I K A : Type} (D : Model I K A)

noncomputable def part (i j : I) := if D.p i = D.p j then D.m j else 0
noncomputable def size (i : I) := total D.ids (part D i)
noncomputable def T (i j : I) := (size D i)⁻¹ * part D i j

private theorem den (i : I) : 0 < size D i := by
  have h (j) : 0 ≤ part D i j := by
    have := D.positive j
    unfold part
    split <;> grind
  have hi : part D i i = D.m i := if_pos rfl
  have a : part D i i ≤ size D i := tsummand h i (D.full i)
  have := D.positive i
  grind

private theorem samePart {i j : I} (h : D.p i = D.p j) : part D i = part D j := by
  funext k
  simp only [part, h]

private theorem row (i : I) : total D.ids (T D i) = 1 := by
  change total D.ids (fun j ↦ (size D i)⁻¹ * part D i j) = 1
  rw [tmul]
  exact Rat.inv_mul_cancel _ (Rat.ne_of_gt (den D i))

private theorem sign (i j : I) : 0 ≤ T D i j := by
  have h := D.positive j
  have hn := den D i
  have h0 : 0 < (size D i)⁻¹ := Rat.inv_pos.mpr hn
  apply Rat.mul_nonneg (Rat.le_of_lt h0)
  unfold part
  split <;> grind

private theorem balance (i j : I) (k : K) : W D k i * T D i j = W D k j * T D j i := by
  unfold W T
  by_cases h : D.p i = D.p j
  · have lhs : part D i j = D.m j := if_pos h
    have rhs : part D j i = D.m i := if_pos h.symm
    have d : size D i = size D j := by rw [size, size, samePart D h]
    rw [lhs,rhs,d,h]
    grind
  · have hn : D.p j ≠ D.p i := Ne.symm h
    simp only [part, if_neg h, if_neg hn, Rat.mul_zero]

theorem average {q : I → Rat} {s : Rat} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ s) :
    ∃ z : I → Rat, (∀ i, 0 ≤ z i ∧ z i ≤ s) ∧
    (∀ i j, D.p i = D.p j → z i = z j) ∧ project D z = project D q := by
  let z := fun i ↦ total D.ids (fun j ↦ T D i j * q j)
  refine ⟨z, ?_, ?_, ?_⟩
  · intro i
    have l (j) : T D i j * q j ≤ T D i j * s :=
      Rat.mul_le_mul_of_nonneg_left (hq j).2 (sign D i j)
    have bound := tle D.ids l
    rw [tmul', row, Rat.one_mul] at bound
    exact ⟨tnn D.ids (fun j ↦ Rat.mul_nonneg (sign D i j) (hq j).1),bound⟩
  · intro i j eq
    have dt : T D i = T D j := by
      funext k
      simp only [T, size, samePart D eq]
    simp only [z, dt]
  · funext k
    calc
      project D z k =
          total D.ids (fun i ↦ total D.ids fun j ↦ W D k j * q j * T D j i) := by
        apply teq
        intro i
        dsimp only [z]
        rw [← tmul]
        apply teq
        intro j
        rw [← Rat.mul_assoc, balance]
        grind
      _ = project D q k := by
        rw [swap D.ids D.ids (fun i j ↦ W D k j * q j * T D j i)]
        apply teq
        intro j
        rw [tmul, row, Rat.mul_one]

theorem formula : Formula := by
  intro I K A D cross along b e hb he
  let s := min (1 : Rat) (b+e)
  have le : s ≤ b + e := by simp only [s, Rat.min_def]; split <;> grind
  funext u
  apply propext
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨h,hh,inc,box⟩ := decompose D b e s hb he rfl v hv
    refine ⟨h, fun i ↦ v i - h i, hh, inc, ?_, ?_⟩
    · intro i
      have := box i
      change 0 ≤ v i - h i ∧ v i - h i ≤ s
      grind
    · apply congrArg (project D)
      funext i
      grind
  · rintro ⟨h,q,hh,inc,box,rfl⟩
    obtain ⟨z,hz,same,eq⟩ := average D box
    refine ⟨(fun i ↦ h i + z i), ?_, ?_⟩
    · refine ⟨?_,?_,?_,?_⟩
      · intro i
        have ha := hh i
        have za := hz i
        grind
      · intro i j r
        have ha := inc i j r
        have zb := hz j
        have za := hz i
        grind
      · intro i j r k
        have ha := inc i j r
        have zn := same i j (along i j r k)
        grind
      · intro i j r t
        have := D.merged i j r t (cross i j r t)
        subst j
        grind
    · funext k
      rw [project_add, project_add, eq]

end Summaries
