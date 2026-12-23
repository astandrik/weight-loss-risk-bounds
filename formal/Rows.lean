import RowStatement

/-! A record-level equivalence. The construction first places points using a score-induced
    precedence, then extends each arm's values by an envelope. -/
namespace Prediction

variable {I A : Type}

private def peak (s : Rat) (f : I → Rat) : List I → Rat
  | [] => s
  | i :: l => max (f i) (peak s f l)

private theorem bounds (l : List I) (s : Rat) (f : I → Rat) (k : Rat)
    (a : s ≤ k) (b : ∀ j, f j ≤ k) : peak s f l ≤ k := by
  induction l with
  | nil => exact a
  | cons i l h =>
    have hi := b i
    simp only [peak, Rat.max_def]
    split <;> assumption

private theorem start (l : List I) (s : Rat) (f : I → Rat) : s ≤ peak s f l := by
  induction l with
  | nil => exact Rat.le_refl
  | cons i l h =>
    simp only [peak, Rat.max_def]
    split <;> grind

private theorem elem (l : List I) (s : Rat) (f : I → Rat) (i : I) (hi : i ∈ l) :
    f i ≤ peak s f l := by
  induction l with
  | nil => simp at hi
  | cons j l h =>
    simp only [List.mem_cons] at hi
    simp only [peak, Rat.max_def]
    rcases hi with rfl|hi
    · split <;> grind
    · have q := h hi
      split <;> grind

private theorem origin (l : List I) (s : Rat) (f : I → Rat) :
    peak s f l = s ∨ ∃ i, peak s f l = f i := by
  induction l with
  | nil => exact Or.inl rfl
  | cons i l h =>
    simp only [peak, Rat.max_def]
    by_cases hi : f i ≤ peak s f l
    · simpa only [if_pos hi] using h
    · right
      exact ⟨i, if_neg hi⟩

private def fits (q : Design I A) (x : I → Rat) : Prop :=
  (∀ i, q.l i ≤ x i ∧ x i ≤ q.u i) ∧
  (∀ i j, x i < x j → q.v i ≤ q.v j + q.B (q.a i) (q.a j) + q.e) ∧
  ∀ i j, x i = x j → q.v i ≤ q.v j + q.B (q.a i) (q.a j)

private theorem placement (q : Design I A) (rows : List I) (full : ∀ i, i ∈ rows)
    (a : Assumptions q) (c : Constraints q) : ∃ x, fits q x := by
  obtain ⟨box, up, tie⟩ := c
  let pre := fun i j ↦ q.v j > q.v i + q.B (q.a j) (q.a i) + q.e
  have pn : ∀ i j, pre i j → q.l i < q.u j := by
    intro i j hij
    have h := up j i
    dsimp [pre] at hij
    grind
  have tr : ∀ i j k, pre i j → pre j k → pre i k := by
    intro i j k hi hj
    have u := a.triangle (q.a k) (q.a i) (q.a j)
    have w := a.nonneg
    dsimp [pre] at *
    grind
  let F := fun i j ↦ if pre j i then q.l j else q.l i
  let t := fun i ↦ peak (q.l i) (F i) rows
  have starts (i) : q.l i ≤ t i := start _ _ _
  have later (i j) (hi : pre i j) : q.l i ≤ t j := by
    have k : F j i ≤ t j := elem rows _ (F j) i (full i)
    simpa only [F, if_pos hi] using k
  have source (i) : ∃ j, t i = q.l j := by
    rcases origin rows (q.l i) (F i) with h|⟨j,h⟩
    · exact ⟨i,h⟩
    · by_cases p : pre j i
      · exact ⟨j, h.trans (if_pos p)⟩
      · exact ⟨i, h.trans (if_neg p)⟩
  have space (i) (lt : q.l i < q.u i) : t i + 3 ≤ q.u i := by
    suffices t i ≤ q.u i - 3 by grind
    apply bounds
    · have l := a.right i i lt
      grind
    · intro j
      by_cases p : pre j i
      · have l := a.right j i (pn j i p)
        simp only [F, if_pos p]
        grind
      · have l := a.right i i lt
        simp only [F, if_neg p]
        grind
  have fixed (i) (h : q.l i = q.u i) : t i = q.l i := by
    have z : t i ≤ q.l i := by
      apply bounds
      · exact Rat.le_refl
      · intro j
        by_cases p : pre j i
        · have lt := pn j i p
          simp only [F, if_pos p]
          grind
        · simp only [F, if_neg p, Rat.le_refl]
    have w := starts i
    grind
  let x := fun i ↦ if q.l i = q.u i then t i else t i + 1 + q.v i
  have sizes (i) : t i ≤ x i ∧ x i ≤ t i + 2 := by
    have o := box i
    dsimp only [x]
    split <;> grind
  have strict (i j) (lt : t i < t j) : x i < x j := by
    obtain ⟨u,hu⟩ := source i
    obtain ⟨v,hv⟩ := source j
    have sep := a.left u v (by grind)
    have q1 := sizes i
    have q2 := sizes j
    grind
  have req (i j) (p : pre i j) : x i < x j := by
    have l : t i ≤ t j := by
      apply bounds
      · exact later i j p
      · intro k
        by_cases d : pre k i
        · simpa only [F, if_pos d] using later k j (tr k i j d p)
        · simpa only [F, if_neg d] using later i j p
    have bef : t i ≤ q.u j - 3 := by
      apply bounds
      · have w := a.right i j (pn i j p)
        grind
      · intro k
        have w := a.right i j (pn i j p)
        by_cases d : pre k i
        · have m := a.right k j (pn k j (tr k i j d p))
          simp only [F, if_pos d]
          grind
        · simp only [F, if_neg d]
          grind
    have z := a.pos (q.a j) (q.a i)
    have m := a.nonneg
    have vj := box j
    have fj := fixed j
    dsimp only [pre] at p
    dsimp only [x]
    split <;> split <;> grind
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i
    have vi := a.valid i
    have l := starts i
    have s := sizes i
    by_cases k : q.l i = q.u i
    · simp only [x, if_pos k, fixed i k] at *
      grind
    · have h := space i (by grind)
      grind
  · intro i j l
    have p := req j i
    dsimp only [pre] at p
    grind
  · intro i j h
    have lt := strict i j
    have gt := strict j i
    have eq : t i = t j := by grind
    have f := fixed i
    have g := fixed j
    have k := tie i j
    have a1 := box i
    have a2 := box j
    have z := a.pos (q.a i) (q.a j)
    dsimp only [x] at h
    split at h <;> split at h <;> grind

private theorem extension (q : Design I A) (rows : List I) (full : ∀ i, i ∈ rows)
    (a : Assumptions q) (box : ∀ i, 0 ≤ q.v i ∧ q.v i ≤ 1)
    (x : I → Rat) (ok : fits q x) : Realizable q := by
  obtain ⟨inside, earlier, tie⟩ := ok
  let term := fun (c : A) (z : Rat) (i : I) ↦
    if x i ≤ z then q.v i - q.B (q.a i) c - (if x i < z then q.e else 0) else 0
  let g := fun c z ↦ peak 0 (term c z) rows
  have nonneg (c z) : 0 ≤ g c z := start _ _ _
  have available (c z i) : term c z i ≤ g c z := elem _ _ _ i (full i)
  have he := a.nonneg
  refine ⟨x,g,inside,?_,?_,?_,?_⟩
  · intro i
    have lo : term (q.a i) (x i) i ≤ g (q.a i) (x i) := available _ _ i
    have hi : g (q.a i) (x i) ≤ q.v i := by
      apply bounds
      · exact (box i).1
      · intro j
        have p := earlier j i
        have q1 := tie j i
        have o := box i
        dsimp only [term]
        split
        · split <;> grind
        · exact o.1
    dsimp only [term] at lo
    have diag := a.zero (q.a i)
    split at lo
    · split at lo <;> grind
    · grind
  · intro c z
    refine ⟨nonneg _ _, ?_⟩
    apply bounds
    · grind
    · intro i
      have u := box i
      have v := a.pos (q.a i) c
      dsimp only [term]
      split
      · split <;> grind
      · grind
  · intro c d z
    have pos := nonneg d z
    have bn := a.pos c d
    apply bounds
    · grind
    · intro i
      have t := available d z i
      have tri := a.triangle (q.a i) d c
      dsimp only [term] at t ⊢
      split at t <;> grind
  · intro c z u zu
    have pos := nonneg c u
    apply bounds
    · grind
    · intro i
      have t := available c u i
      dsimp only [term] at t ⊢
      split at t <;> grind

/-- Exact record-level feasibility on finite rank endpoints, including all forced ties. -/
theorem compatible : RowTarget := by
  intro I A q rows full a
  constructor
  · rintro ⟨x, g, inside, observed, limit, drift, shape⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [← observed]
      exact limit _ _
    · intro i j h
      have le : x i ≤ x j := Rat.le_trans (inside i).2 (Rat.le_trans h (inside j).1)
      have u := shape (q.a i) (x i) (x j) le
      have v := drift (q.a i) (q.a j) (x j)
      have h1 := observed i
      have h2 := observed j
      grind
    · intro i j li lj eq
      have hi := inside i
      have hj := inside j
      have same : x i = x j := by grind
      have u := drift (q.a i) (q.a j) (x j)
      rw [← observed i, ← observed j, same]
      exact u
  · intro c
    obtain ⟨x,h⟩ := placement q rows full a c
    exact extension q rows full a c.1 x h

end Prediction
