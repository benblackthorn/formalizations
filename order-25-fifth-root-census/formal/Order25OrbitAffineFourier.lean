module

public import Order25OrbitAffineCharacter
public import Order25OrbitAffineLine
public import Order25OrbitAffineFiveLine

public section

/- Order-five reduction inside the λ≠0 branch. All differences below
   refer to the original rows and all columns of one surface. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
open TransposeJoin

/-- Every difference of distinct rows of the five by five offset table takes all five values. -/
def AllFive (D : Surface) : Prop :=
  ∀ s t : Five, s ≠ t → Function.Surjective (fun k => D s k-D t k)

/-- Subtract the row and column through zero and add their common entry back. -/
def corner (D : Surface) (s k : Five) : Five :=
  D s k - D 0 k - (D s 0 - D 0 0)

theorem all_corner {D : Surface} (h : AllFive D) : AllFive (corner D) := by
  intro s t ne v
  obtain ⟨k,e⟩ := h s t ne (v+D s 0-D t 0)
  change D s k-D t k=v+D s 0-D t 0 at e
  refine ⟨k,?_⟩
  change corner D s k - corner D t k = v
  calc
    _ = D s k-D t k-D s 0+D t 0 := by unfold corner; ring
    _ = _ := by rw [e]; ring

theorem fourier_five (D : Surface) (h : AllFive D) :
    ∃ a b : Equiv.Perm Five, ∀ s k : Five,
      D s k = a s*b k + (D s 0-D 0 0) + D 0 k := by
  have row (s : Five) (nz : s≠0) : Function.Surjective (corner D s) := by
    intro v
    obtain ⟨k,hk⟩ := all_corner h s 0 nz v
    exact ⟨k, by simpa [corner] using hk⟩
  let b := relabel (corner D 1) (row 1 (by decide))
  have bval (k : Five) : b k=corner D 1 k := rfl
  have b0 : b 0=0 := by simp [bval,corner]
  let f (s x : Five) := corner D s (b.symm x)
  have bback : b.symm 0=0 := b.injective ((b.apply_symm_apply 0).trans b0.symm)
  have first (x : Five) : f 1 x=x := b.apply_symm_apply x
  have value (s k : Five) : f s (b k)=corner D s k := by
    unfold f
    rw [Equiv.symm_apply_apply]
  have mult (s x : Five) : f s x = f s 1*x := by
    by_cases h0 : s=0
    · simp [h0,f,corner]
    by_cases h1 : s=1
    · rw [h1,first,first,one_mul]
    refine linear_five (f s) ?_ ?_ ?_ x
    · simp [f,bback,corner]
    · intro v
      obtain ⟨k,e⟩ := row s h0 v
      exact ⟨b k,(value s k).trans e⟩
    · intro v
      obtain ⟨k,e⟩ := all_corner h s 1 h1 v
      refine ⟨b k,?_⟩
      change f s (b k)-b k=v
      rw [value,bval]
      exact e
  have at_k (s k : Five) : corner D s k = f s 1*b k :=
    (value s k).symm.trans (mult s (b k))
  have sep : Function.Injective (fun s => f s 1) := by
    intro s t same
    apply Classical.byContradiction
    intro ne
    obtain ⟨k,e⟩ := all_corner h s t ne 1
    change corner D s k - corner D t k = 1 at e
    change f s 1 = f t 1 at same
    rw [at_k,at_k,same,sub_self] at e
    exact (by decide : (0:Five) ≠ 1) e
  refine ⟨relabel (fun s => f s 1) (Finite.injective_iff_surjective.mp sep),b,?_⟩
  intro s k
  change D s k=f s 1*b k+(D s 0-D 0 0)+D 0 k
  rw [← at_k]
  unfold corner
  ring

/-- The sum of the inner Fourier product and an independent outer exponent table. -/
@[expose]
def separated (D : Surface) : Table := fun i j => i.2*j.2+D i.1 j.1

theorem small_full (D : Surface) (h : Full (separated D)) : AllFive D := by
  intro s t ne v
  have diff : ((s,0) : Site) ≠ (t,0) := fun e => ne (congrArg Prod.fst e)
  obtain ⟨j,e⟩ := h (s,0) (t,0) diff v
  exact ⟨j.1,by simpa [separated] using e⟩

/-- Permute the outer label while preserving each inner position. -/
@[expose]
def liftFirst (a : Equiv.Perm Five) : Equiv.Perm Site where
  toFun i := (a i.1,i.2)
  invFun i := (a.symm i.1,i.2)
  left_inv _ := Prod.ext (a.symm_apply_apply _) rfl
  right_inv _ := Prod.ext (a.apply_symm_apply _) rfl

/-- Exchange the two coordinates and permute the old outer label with b. -/
def exchangeSlots (b : Equiv.Perm Five) : Equiv.Perm Site where
  toFun j := (j.2,b j.1)
  invFun j := (b.symm j.2,j.1)
  left_inv _ := Prod.ext (b.symm_apply_apply _) rfl
  right_inv _ := Prod.ext rfl (b.apply_symm_apply _)

/-- One zero-grid class. The slot exchange converts s·k+u·x to u·k+s·x,
    not an extra transpose or an extra Fourier orbit. -/
theorem separated_blank (D : Surface) (h : Full (separated D)) :
    Ordinary (array blank) (separated D) := by
  obtain ⟨a,b,e⟩ := fourier_five D (small_full D h)
  refine ⟨⟨liftFirst a,exchangeSlots b,fun i => D i.1 0-D 0 0,fun j => D 0 j.1⟩,?_⟩
  rintro ⟨s,u⟩ ⟨k,x⟩
  change u*x+D s k = u*x+a s*b k+face blank (a s) x+(D s 0-D 0 0)+D 0 k
  rw [zero_face,e s k]
  ring

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
