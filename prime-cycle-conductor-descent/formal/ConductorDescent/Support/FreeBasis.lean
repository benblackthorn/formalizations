module

public import ConductorDescent.Statements.FreeCoordinates
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Integer coordinates on the space of free phases

The kernel is a direct summand. Indeed the image, being a finitely
generated torsion-free abelian group, is free. This also explains why
inverting the parameterization will require only integer exponents.
-/

public section

namespace ConductorDescent.Slot

universe u

variable {G : Type u} [Group G] {h s : ℕ} [NeZero h]
variable {C : Book G h} {L : LagBook G h} {X : Fin s → Values h ℤ}

private abbrev Entry (G : Type u) := Option G ⊕ Option G

private abbrev Tests (L : LagBook G h) :=
  Bool ⊕ {t : G × Entry G × Entry G // t.1 ≠ 1 ∧ L t.1 t.2.1 = L t.1 t.2.2}

private def conditions (C : Book G h) (L : LagBook G h) :
    Values h ℤ →ₗ[ℤ] Tests L → ℤ where
  toFun x := Sum.elim (fun b => x b 0) fun p =>
    incidenceValue x (stepEdge C p.val.1 p.val.2.1) -
      incidenceValue x (stepEdge C p.val.1 p.val.2.2)
  map_add' x y := by
    funext i
    cases i <;> simp [incidenceValue]
    ring
  map_smul' a x := by
    funext i
    cases i <;> simp [incidenceValue, mul_sub]

private theorem member {x : Values h ℤ} :
    x ∈ LinearMap.ker (conditions C L) ↔ Free C L x := by
  rw [LinearMap.mem_ker]
  constructor
  · intro e
    exact ⟨fun b => congrFun e (.inl b), fun t ht i j he =>
      sub_eq_zero.mp (congrFun e (.inr ⟨(t, i, j), ht, he⟩))⟩
  rintro ⟨zero, eq⟩
  funext i
  rcases i with b | ⟨⟨t, i, j⟩, ht, he⟩
  · exact zero b
  exact sub_eq_zero.mpr (eq t ht i j he)

/-- The lattice of all integral solutions has a finite basis. -/
theorem free_basis (C : Book G h) (L : LagBook G h) :
    ∃ (s : ℕ) (X : Fin s → Values h ℤ), FreeBasis C L X := by
  let K := LinearMap.ker (conditions C L)
  let B := Module.finBasis ℤ K
  refine ⟨_, fun i => (B i).val, fun i => member.mp (B i).property, ?_⟩
  intro x hx
  let y : K := ⟨x, member.mpr hx⟩
  have expansion (v : Fin (Module.finrank ℤ K) → ℤ) :
      (∀ b j, x b j = ∑ i, v i * (B i).val b j) ↔ y = B.equivFun.symm v := by
    rw [Module.Basis.equivFun_symm_apply, Subtype.ext_iff]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, funext_iff,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, y]
  exact ⟨B.equivFun y, (expansion _).mpr (B.equivFun.symm_apply_apply y).symm,
    fun v hv => (B.equivFun.symm.injective
      (((expansion v).mp hv).symm.trans (B.equivFun.symm_apply_apply y).symm))⟩

/-- Subtract a lift of the image to project onto the kernel. -/
private theorem retract (C : Book G h) (L : LagBook G h) :
    ∃ p : Values h ℤ →ₗ[ℤ] LinearMap.ker (conditions C L), ∀ x, p x.val = x := by
  let D := conditions C L
  obtain ⟨f, hf⟩ := LinearMap.exists_rightInverse_of_surjective D.rangeRestrict
    (LinearMap.range_rangeRestrict D)
  let P := LinearMap.id - f.comp D.rangeRestrict
  have inK (x : Values h ℤ) : P x ∈ LinearMap.ker D := by
    have eq : D.rangeRestrict (f (D.rangeRestrict x)) = D.rangeRestrict x :=
      DFunLike.congr_fun hf (D.rangeRestrict x)
    change D (x - f (D.rangeRestrict x)) = 0
    rw [map_sub, sub_eq_zero]
    exact (congrArg Subtype.val eq).symm
  refine ⟨P.codRestrict _ inK, fun x => Subtype.ext ?_⟩
  have eq : D.rangeRestrict x.val = 0 := Subtype.ext x.property
  change x.val - f (D.rangeRestrict x.val) = x.val
  rw [eq, map_zero, sub_zero]

/-- Any basis of the free directions admits integral dual coordinates
on the whole of the slot lattice. -/
theorem FreeBasis.dual (B : FreeBasis C L X) :
    ∃ a : Values h ℤ →ₗ[ℤ] Fin s → ℤ,
      ∀ i j, a (X i) j = if i = j then 1 else 0 := by
  let K := LinearMap.ker (conditions C L)
  let Y : Fin s → K := fun i => ⟨X i, member.mpr (B.1 i)⟩
  let F : (Fin s → ℤ) →ₗ[ℤ] K :=
    { toFun := fun u => ∑ i, u i • Y i
      map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
  have uniq (x : K) : ∃! u, F u = x := by
    have h := B.2 x.val (member.mp x.property)
    simpa only [F, LinearMap.coe_mk, AddHom.coe_mk, Subtype.ext_iff, Submodule.coe_sum,
      Submodule.coe_smul_of_tower, funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Y, eq_comm] using h
  have bij : Function.Bijective F :=
    ⟨fun u v h => (uniq (F v)).unique h rfl, fun x => (uniq x).exists⟩
  obtain ⟨p, hp⟩ := retract C L
  let E := LinearEquiv.ofBijective F bij
  refine ⟨E.symm.toLinearMap.comp p, fun i j => ?_⟩
  have eval : E (fun k => if i = k then (1 : ℤ) else 0) = Y i := by
    change (∑ k, (if i = k then (1 : ℤ) else 0) • Y k) = Y i
    simp [ite_smul]
  change E.symm (p (Y i).val) j = _
  rw [hp, ← eval, E.symm_apply_apply]

end ConductorDescent.Slot
