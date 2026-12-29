module

public import Order25GapPairStack
public import Order25GapPairTangent
import Order25GapPairRational

public section

/- The two fields start with the very same board b at the positive
   first clock. The simultaneous space uses one packed variable. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair

open Sampling

/-- The complex solutions common to the coefficient systems for all embeddings. -/
abbrev joint (b : Bool) := stack ℂ b Finset.univ

theorem rational_space (b : Bool) :
    tangent (Rat.castHom ℂ) (board b 1) = stack ℚ b Finset.univ := by
  apply Submodule.ext
  intro X
  exact (rational_rows b 1 (by decide) X).trans (stack_iff ℚ b X).symm

theorem rational_dimension (b : Bool) :
    fullDim (Rat.castHom ℂ) (board b 1) = Module.finrank ℂ ↥(joint b) := by
  obtain ⟨J,hr,hc⟩ :=
    corresponding b Finset.univ _ (Nat.lt_succ_self (Finset.univ : Finset Key).card)
  rw [full_read,rational_space]
  exact (dimension hr).trans (dimension hc).symm

theorem joint_iff (b : Bool) (X : V) :
    X ∈ joint b ↔ ∀ u : F, u ≠ 0 → packed b u (pack X) = pack X := by
  have e : extend (RingHom.id ℂ) X = X := by
    apply Matrix.ext
    intro i j
    rfl
  have h := all_modes b (RingHom.id ℂ) X
  rw [e] at h
  exact (stack_iff ℂ b X).trans h

/-- Fourier coordinates whose inverse transform lies in the velocity subspace S. -/
@[expose]
def packet (S : Submodule ℂ V) : Submodule ℂ Modes where
  carrier := {x | frame x ∈ S}
  zero_mem' := by
    change frame 0 ∈ S
    rw [map_zero]
    exact S.zero_mem
  add_mem' := by
    intro x y hx hy
    change frame (x+y) ∈ S
    rw [map_add]
    exact S.add_mem hx hy
  smul_mem' := by
    intro c x hx
    change frame (c • x) ∈ S
    rw [map_smul]
    exact S.smul_mem _ hx

/-- The inverse Fourier transform identifies these modes linearly with S. -/
def representation (S : Submodule ℂ V) : ↥(packet S) ≃ₗ[ℂ] ↥S where
  toFun x := ⟨frame x.val,x.property⟩
  invFun X := ⟨pack X.val,by
    change unpack (pack X.val) ∈ S
    rw [unpack_pack]
    exact X.property⟩
  left_inv x := Subtype.ext (pack_unpack x.val)
  right_inv X := Subtype.ext (unpack_pack X.val)
  map_add' x y := Subtype.ext (map_add frame x.val y.val)
  map_smul' c x := Subtype.ext (map_smul frame c x.val)

/-- Fourier coordinates for solutions at the primary embedding alone. -/
abbrev oneClock (b : Bool) := packet (single b)
/-- Fourier coordinates for velocities that solve the equations at all four embeddings. -/
abbrev allClocks (b : Bool) := packet (joint b)

theorem one_iff (b : Bool) (x : Modes) :
    x ∈ oneClock b ↔ packed b 1 x = x := by
  change unpack x ∈ single b ↔ _
  rw [single_iff,pack_unpack]

theorem every_iff (b : Bool) (x : Modes) :
    x ∈ allClocks b ↔ ∀ u : F, u ≠ 0 → packed b u x = x := by
  change unpack x ∈ joint b ↔ _
  rw [joint_iff,pack_unpack]

theorem scalar_descent (b : Bool) :
    fullDim Complex.ofRealHom (board b 1) = Module.finrank ℂ ↥(oneClock b) ∧
    fullDim (Rat.castHom ℂ) (board b 1) = Module.finrank ℂ ↥(allClocks b) :=
  ⟨(real_dimension (board b 1)).trans (representation (single b)).finrank_eq.symm,
    (rational_dimension b).trans (representation (joint b)).finrank_eq.symm⟩

end LegendrePairs.Order25.FifthCensus.GapPair
end
