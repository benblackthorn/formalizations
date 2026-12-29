module

public import Order25GapPairGeneralShape

public section

/- Physical reindexing: shift the exceptional key to 4, send the row centre to
   1, and retain every offset at its actual slot. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.General

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Permute row cycles with no change of position within a cycle. -/
def rowsAt (r : Equiv.Perm F) : Equiv.Perm Axis where
  toFun i := (r i.1,i.2)
  invFun i := (r.symm i.1,i.2)
  left_inv i := by simp
  right_inv i := by simp

/-- Translate each fibre by d and divide its inner coordinate by the prescribed scale. -/
def colsAt (d : F) (a : F → F) (n : ∀ k, a k ≠ 0) : Equiv.Perm Axis where
  toFun j := (j.1+d,(a j.1)⁻¹*j.2)
  invFun j := (j.1-d,a (j.1-d)*j.2)
  left_inv j := by
    change (j.1+d-d,a (j.1+d-d)*((a j.1)⁻¹*j.2))=j
    rw [add_sub_cancel_right,← mul_assoc,mul_inv_cancel₀ (n _),one_mul]
  right_inv j := by
    change (j.1-d+d,(a (j.1-d))⁻¹*(a (j.1-d)*j.2))=j
    rw [sub_add_cancel,← mul_assoc,inv_mul_cancel₀ (n _),one_mul]

/-- Use slope table Q with offsets read after the row permutation and fibre translation. -/
def place (T : PhaseTable) (r : Equiv.Perm F) (d : F)
    (Q : F → F → F) : EMatrix := fun i j =>
  i.2*j.1 + Q i.1 j.1 * j.2 + T (r i.1,j.1+d)

theorem set_keys (P : Rays) (T : PhaseTable) (r : Equiv.Perm F) (d : F)
    (Q : F → F → F)
    (e : ∀ k, ∃ a b : F, a ≠ 0 ∧ ∀ x, P (k+d) (r x) = a * Q x k + b) :
    Compare (letter P T) (place T r d Q) := by
  classical
  let a := fun k => Classical.choose (e k)
  let b := fun k => Classical.choose (Classical.choose_spec (e k))
  have read (k) : a k ≠ 0 ∧ ∀ x, P (k+d) (r x) = a k * Q x k + b k :=
    Classical.choose_spec (Classical.choose_spec (e k))
  have nz := fun k => (read k).1
  refine compare_iff.mpr ⟨rowsAt r,colsAt d a nz,fun i => -(i.2*d),
    fun j => -((a j.1)⁻¹*j.2*b j.1),?_⟩
  rintro ⟨s,z⟩ ⟨k,y⟩
  change z*k+Q s k*y+T (r s,k+d) =
    z*(k+d)+T (r s,k+d)+(a k)⁻¹*y*P (k+d) (r s) + -(z*d) + -((a k)⁻¹*y*b k)
  have cancel : (a k)⁻¹*y*(a k*Q s k) = y*Q s k := by
    calc
      _ = ((a k)⁻¹*a k)*(y*Q s k) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (nz _),one_mul]
  rw [(read k).2 s,mul_add ((a k)⁻¹*y),cancel]
  ring

/-- Every fibre has the identity row permutation. -/
@[expose]
def basic : Rays := fun _ => Equiv.refl F

theorem plain_order {P : Rays} (T : PhaseTable) (u : Uniform P) :
    ∃ D : PhaseTable, Compare (letter P T) (letter basic D) := by
  obtain ⟨s,plain⟩ := u
  have h := set_keys P T s 0 (fun x _ => x) (by
    intro k
    rw [add_zero]
    exact plain k)
  refine ⟨fun p => T (s p.1,p.2+0),?_⟩
  have eq : place T s 0 (fun x _ => x) = letter basic (fun p => T (s p.1,p.2+0)) := by
    funext i j
    change i.2*j.1+i.1*j.2+T (s i.1,j.1+0) =
      i.2*j.1 + T (s i.1,j.1+0) + j.2*i.1
    ring
  rw [← eq]
  exact h

/-- Shift the input of the row permutation so that one maps to the old value at b. -/
def sendCentre (s : Equiv.Perm F) (b : F) : Equiv.Perm F where
  toFun x := s (x-1+b)
  invFun y := s.symm y - b + 1
  left_inv x := by simp
  right_inv y := by simp

theorem single_order {P : Rays} (T : PhaseTable) (u : Single P) :
    ∃ D : PhaseTable, Compare (letter P T) (chart D) := by
  obtain ⟨s,j,b,cube,plain⟩ := u
  let r := sendCentre s b
  let d := j-4
  refine ⟨fun p => T (r p.1,p.2+d),?_⟩
  apply set_keys P T r d specialLabel
  intro k
  have test : k+d=j ↔ k=4 := by
    unfold d
    exact (show ∀ x y : F, x+(y-4)=y ↔ x=4 by decide) k j
  by_cases e : k=4
  · obtain ⟨a,c,n,data⟩ := cube
    refine ⟨a,c-a,n,?_⟩
    intro x
    change P (k+d) (s (x-1+b)) = _
    dsimp only at data
    rw [test.mpr e,data,add_sub_cancel_right,Strips.physical_ray,e,sub_self,
      Strips.ray,ite_eq_left rfl]
    ring
  · obtain ⟨a,c,n,data⟩ := plain (k+d) (fun g => e (test.mp g))
    refine ⟨a,c+a*(b-1),n,?_⟩
    intro x
    change P (k+d) (s (x-1+b)) = _
    dsimp only at data
    rw [data,Strips.physical_ray,Strips.ray,ite_eq_right (sub_ne_zero.mpr e)]
    ring

theorem high_placement {P : Rays} {T : PhaseTable}
    (high : 48 ≤ signed phase (letter P T)) :
    (∃ D : PhaseTable, Compare (letter P T) (letter basic D)) ∨
    (∃ D : PhaseTable, Compare (letter P T) (chart D)) :=
  (sharp_shape high).imp (plain_order T) (single_order T)

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.General
end
