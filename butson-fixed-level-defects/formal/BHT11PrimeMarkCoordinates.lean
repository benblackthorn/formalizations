module

public import BHT11PrimeMarkSpace

public section

namespace BHT11Prime.MarkCut
variable {I K : Type} [Field K] [DecidableEq I]

theorem project_mem (L : Submodule K (Matrix I I K)) (a b : I)
    (strips_in : ∀ c : Parameters K b, strips b c ∈ L) (X : L) :
    project a b X.val ∈ marked L a b := by
  refine ⟨L.sub_mem X.property (strips_in (read a b X.val)), ?_, ?_⟩
  · intro j
    rw [entry]; ring
  · intro i
    rw [entry]; ring

theorem read_back (L : Submodule K (Matrix I I K)) (a b : I)
    (c : Parameters K b) (Y : marked L a b) :
    read a b (strips b c + Y.val) = c := by
  obtain ⟨_,row,col⟩ := (mem_marked L a b _).1 Y.property
  apply Prod.ext
  · funext i
    change (c.1 i + insertZero b c b) + Y.val i b = c.1 i
    simp [insertZero, col i]
  · funext j
    change (c.1 a + insertZero b c j.val + Y.val a j.val) -
      (c.1 a + insertZero b c b + Y.val a b) = c.2 j
    simp [insertZero, j.property, row]

theorem project_back (L : Submodule K (Matrix I I K)) (a b : I)
    (c : Parameters K b) (Y : marked L a b) :
    project a b (strips b c + Y.val) = Y.val := by
  rw [project, read_back L a b c Y]
  apply Matrix.ext
  intro i j
  change strips b c i j + Y.val i j - strips b c i j = Y.val i j
  ring

theorem restore (a b : I) (X : Matrix I I K) :
    strips b (read a b X) + project a b X = X := by
  apply Matrix.ext
  intro i j
  change strips b (read a b X) i j + (X i j - strips b (read a b X) i j) = X i j
  ring

theorem insert_add (b : I) (c d : Parameters K b) (j : I) :
    insertZero b (c+d) j = insertZero b c j + insertZero b d j := by
  by_cases hj : j = b
  · subst j; simp [insertZero]
  · simp only [insertZero, dite_eq_right hj]; rfl

theorem insert_scale (b : I) (u : K) (c : Parameters K b) (j : I) :
    insertZero b (u • c) j = u * insertZero b c j := by
  by_cases hj : j = b
  · subst j; simp [insertZero]
  · simp only [insertZero, dite_eq_right hj]; rfl

/-- Split a linear solution space into row and column phase parameters and a marked remainder. -/
def coordinates (L : Submodule K (Matrix I I K)) (a b : I)
    (strips_in : ∀ c : Parameters K b, strips b c ∈ L) :
    (Parameters K b × ↥(marked L a b)) ≃ₗ[K] ↥L where
  toFun z := ⟨strips b z.1 + z.2.val,
    L.add_mem (strips_in z.1) ((mem_marked L a b _).1 z.2.property).1⟩
  invFun X := (read a b X.val, ⟨project a b X.val, project_mem L a b strips_in X⟩)
  left_inv := by
    rintro ⟨c,Y⟩
    exact Prod.ext (read_back L a b c Y) (Subtype.ext (project_back L a b c Y))
  right_inv := by
    intro X
    exact Subtype.ext (restore a b X.val)
  map_add' := by
    rintro ⟨c,X⟩ ⟨d,Y⟩
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change (c.1 i + d.1 i + insertZero b (c+d) j) + (X.val i j + Y.val i j) =
      (c.1 i + insertZero b c j + X.val i j) + (d.1 i + insertZero b d j + Y.val i j)
    rw [insert_add]
    ring
  map_smul' := by
    rintro u ⟨c,X⟩
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change (u * c.1 i + insertZero b (u • c) j) + u * X.val i j =
      u * (c.1 i + insertZero b c j + X.val i j)
    rw [insert_scale]
    ring

end BHT11Prime.MarkCut
