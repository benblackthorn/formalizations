module

public import RFT41C14BoundaryTrap

public section

/- Read the repeated and omitted keys before translating or dilating;
   the other two short keys are preimages under this exact bijection. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

attribute [local instance] RF.T41.Fourteen.primeSeven

/-- Affine parametrization with given starting point and step. -/
@[expose] def addr (e d t : K) := e+d*t

/-- Normalize a double position to zero and a missing position to one. -/
structure Scale (Y Z : Layer) (e d y z : K) : Prop where
  nz : d ≠ 0
  start : addr e d 0 ∈ Y ∧ addr e d 0 ∈ Z
  stop : addr e d 1 ∉ Y ∧ addr e d 1 ∉ Z
  rest : ∀ t, t ≠ 0 → t ≠ 1 → (addr e d t ∈ Y ∨ addr e d t ∈ Z) ∧
    ¬ (addr e d t ∈ Y ∧ addr e d t ∈ Z)
  y0 : y ≠ 0
  y1 : y ≠ 1
  z0 : z ≠ 0
  z1 : z ≠ 1
  yz : y ≠ z
  bits : ∀ t, t ≠ 0 → stripe Z (addr e d t) = stripe {y,z} t

theorem normalize (Y Z : Layer) (pair : (Y ∩ Z).card = 1)
    (miss : ((Y ∪ Z)ᶜ).card = 1) (zs : Z.card = 3) :
    ∃ e d y z, Scale Y Z e d y z := by
  obtain ⟨e,E⟩ := singleton_key _ pair
  obtain ⟨c,C⟩ := singleton_key _ miss
  have base := Finset.mem_inter.mp ((E e).mpr rfl)
  have gone := Finset.mem_compl.mp ((C c).mpr rfl)
  have ce : c ≠ e := fun eq => gone (eq.symm ▸ Finset.mem_union.mpr (Or.inl base.1))
  let d := c-e
  have nz : d ≠ 0 := sub_ne_zero.mpr ce
  let τ := shift e d nz
  have s0 : τ 0 = e := by change e+d*0 = e; ring
  have s1 : τ 1 = c := by change e+(c-e)*1 = c; ring
  have inj (u v : K) : τ u = τ v ↔ u = v :=
    ⟨fun h => τ.injective h,fun h => congrArg τ h⟩
  have k0 (t : K) : τ t = e ↔ t = 0 := by
    exact ⟨fun h => τ.injective (h.trans s0.symm), fun h => (congrArg τ h).trans s0⟩
  have k1 (t : K) : τ t = c ↔ t = 1 := by
    exact ⟨fun h => τ.injective (h.trans s1.symm), fun h => (congrArg τ h).trans s1⟩
  have er : (Z.erase e).card = 2 := by
    rw [Finset.card_erase_of_mem base.2,zs]
  obtain ⟨i,j,ij,cut⟩ := two_keys _ er
  obtain ⟨y,rfl⟩ := τ.surjective i
  obtain ⟨z,rfl⟩ := τ.surjective j
  have valid (t : K) (ht : τ t ∈ Z.erase e) : t ≠ 0 ∧ t ≠ 1 := by
    obtain ⟨notE,inZ⟩ := Finset.mem_erase.mp ht
    exact ⟨fun eq => notE ((k0 t).mpr eq),fun eq => gone
      (Finset.mem_union.mpr (Or.inr (((k1 t).mpr eq) ▸ inZ)))⟩
  have hy := valid y (by rw [cut]; simp)
  have hz := valid z (by rw [cut]; simp)
  refine ⟨e,d,y,z,nz,?_,?_,?_,hy.1,hy.2,hz.1,hz.2,fun eq => ij (congrArg τ eq),?_⟩
  · change τ 0 ∈ Y ∧ τ 0 ∈ Z
    rwa [s0]
  · change τ 1 ∉ Y ∧ τ 1 ∉ Z
    rw [s1]
    exact ⟨fun a => gone (Finset.mem_union.mpr (Or.inl a)),
      fun a => gone (Finset.mem_union.mpr (Or.inr a))⟩
  · intro t t0 t1
    change (τ t ∈ Y ∨ τ t ∈ Z) ∧ ¬(τ t ∈ Y ∧ τ t ∈ Z)
    constructor
    · by_contra bad
      exact t1 ((k1 t).mp ((C _).mp (Finset.mem_compl.mpr fun p => bad (Finset.mem_union.mp p))))
    · exact fun p => t0 ((k0 t).mp ((E _).mp (Finset.mem_inter.mpr p)))
  · intro t t0
    have same : τ t ∈ Z ↔ t ∈ ({y,z}:Layer) := by
      have h : τ t ≠ e := fun eq => t0 ((k0 t).mp eq)
      have side : τ t ∈ Z ↔ τ t ∈ Z.erase e := by simp [h]
      rw [side,cut]
      simp only [Finset.mem_insert,Finset.mem_singleton,inj]
    change stripe Z (τ t) = _
    simp only [stripe,same]

theorem make_pair (d i j : K) (hd : d ≠ 0) (ij : i ≠ j) :
    ∃ p a : K, a ≠ 0 ∧ p-a = i*d ∧ p+a = j*d := by
  let a := 4*((j-i)*d)
  have nz : a ≠ 0 := mul_ne_zero (by decide) (mul_ne_zero (sub_ne_zero.mpr ij.symm) hd)
  refine ⟨i*d+a,a,nz,add_sub_cancel_right _ _,?_⟩
  calc
    _ = i*d + 8*((j-i)*d) := by unfold a; ring
    _ = _ := by rw [show (8:K) = 1 by decide]; ring

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
