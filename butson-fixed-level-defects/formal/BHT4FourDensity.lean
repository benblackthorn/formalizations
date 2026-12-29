module

public import BHT4Coboundary
public import BHT4Separating
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UrysohnsLemma

public section

/- The two extrema use different cosets and opposite inequalities.
   There is no limit interchange and no asserted Kronecker theorem. -/
namespace BHT4Block.Density

open BHP3CRT.Cubic.Quintic.Phases

theorem no_proper {p : Four} (free : Nonresonant p) (H : Subgroup Four)
    (closed : IsClosed (H : Set Four)) (hp : p ∈ H) :
    (H : Set Four) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  change y ∈ H
  by_contra miss
  let T : Set Four := (fun t : Four => t*y⁻¹) ⁻¹' (H : Set Four)
  have right : Continuous (fun _ : Four => y⁻¹) := continuous_const
  have ct : IsClosed T := closed.preimage (continuous_id.mul right)
  have ty : y ∈ T := by
    change y*y⁻¹ ∈ H
    rw [mul_inv_cancel]
    exact H.one_mem
  have step (t : Four) (ht : t ∈ T) : p*t ∈ T := by
    change t*y⁻¹ ∈ H at ht
    change p*t*y⁻¹ ∈ H
    rw [mul_assoc]
    exact H.mul_mem hp ht
  have dis : Disjoint (H : Set Four) T := by
    apply Set.disjoint_left.mpr
    intro t ht kt
    change t*y⁻¹ ∈ H at kt
    have joined := H.mul_mem (H.inv_mem ht) kt
    rw [← mul_assoc, inv_mul_cancel, one_mul] at joined
    have back := H.inv_mem joined
    rw [inv_inv] at back
    exact miss back
  obtain ⟨u,lo,hi,_⟩ := exists_continuous_zero_one_of_isClosed closed ct dis
  obtain ⟨f,hf,near⟩ := approximate u u.continuous (1/3) (by norm_num)
  obtain ⟨s,G,cg,eq⟩ := real_split free hf
  obtain ⟨x,hx,low⟩ :=
    closed.isCompact.exists_isMinOn ⟨1,H.one_mem⟩ cg.continuousOn
  obtain ⟨z,hz,high⟩ :=
    ct.isCompact.exists_isMaxOn ⟨y,ty⟩ cg.continuousOn
  have xmin : G x ≤ G (p*x) := isMinOn_iff.mp low _ (H.mul_mem hp hx)
  have zmax : G (p*z) ≤ G z := isMaxOn_iff.mp high _ (step z hz)
  have ux : u x = 0 := lo hx
  have uz : u z = 1 := hi hz
  have ax := near x
  have az := near z
  rw [ux, sub_zero, Real.norm_eq_abs] at ax
  rw [uz, Real.norm_eq_abs] at az
  have small : s < 1/3 := by linarith only [eq x, xmin, (abs_lt.mp ax).2]
  have large : 2/3 < s := by linarith only [eq z, zmax, (abs_lt.mp az).1]
  linarith only [small,large]

end BHT4Block.Density
