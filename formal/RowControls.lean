import Rows

/-! Check that triangle inequalities and forced coincidences have mathematical content. -/
namespace Prediction

/-- Two records, at the same marker, in different arms. A third unobserved arm must
    be extendible at this marker as well. -/
def nonmetric : Design Bool Nat where
  a i := if i then 2 else 0
  l _ := 0
  u _ := 0
  v i := if i then 1 else 0
  e := 0
  B a c := if a = 0 ∧ c = 2 ∨ a = 2 ∧ c = 0 then 1 else 0

theorem absent_arm : Constraints nonmetric ∧ ¬ Realizable nonmetric := by
  constructor
  · unfold Constraints
    simp only [nonmetric]
    grind
  · rintro ⟨x,g,inside,obs,_,h,_⟩
    have u := h 2 1 0
    have v := h 1 0 0
    have on := inside true
    have off := inside false
    have p := obs true
    have t := obs false
    simp [nonmetric] at u v on off p t
    grind

def singletons : Design Bool Bool where
  a i := i
  l _ := 0
  u _ := 0
  v i := if i then 1 else 0
  e := 1
  B _ _ := 0

/-- Same coordinates cannot have two values of a common curve, even when e is one. -/
theorem forced_tie :
    (∀ i j, singletons.u i ≤ singletons.l j →
       singletons.v i ≤ singletons.v j + singletons.B i j + singletons.e)
    ∧ ¬ Realizable singletons := by
  constructor
  · simp only [singletons]
    grind
  · rintro ⟨x,g,inside,obs,_,h,_⟩
    have u := h true false 0
    have on := inside true
    have off := inside false
    have p := obs true
    have t := obs false
    simp [singletons] at u on off p t
    grind

def free : Design Bool Bool where
  a i := i
  l _ := 0
  u _ := 3
  v i := if i then 1 else 0
  e := 0
  B _ _ := 0

/-- Two overlapping, individually free intervals permit opposite extreme scores. -/
theorem split_tie : Realizable free := by
  apply (compatible Bool Bool free [true,false] (by simp) ?_).mpr
  · unfold Constraints
    simp only [free]
    grind
  · constructor <;> simp only [free] <;> grind

end Prediction
