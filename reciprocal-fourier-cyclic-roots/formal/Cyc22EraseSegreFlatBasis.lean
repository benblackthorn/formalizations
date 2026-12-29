module

public import Cyc22EraseSegreFlatPeel
public import Cyc22EraseSegreUniform

public section

/- Lift a basis of the entire special algebra. No reducedness or
   generic degree is implicit in the choice of representatives. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.FibreBasis
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {ι : Type} [Fintype ι]

variable {s : R} {B : ι → R} {K : Finset R} {P : Param} {q a : ℂ}

/-- Representability by the chosen family after clearing powers of one polynomial. -/
@[expose] def Cover (s : R) (B : ι → R) (Q : Param) :=
  ∀ x : R, ∃ n : ℕ, Made s B (ev s Q ^ n * x)

theorem opened (basis : Frame s B) (p0 : ev (0:ℂ) P = 1)
    (cover : ∀ x, ∃ j : ℕ, SpanP s K (ev s P ^ j * x)) :
    ∃ Q : Param, ev (0:ℂ) Q = 1 ∧ Cover s B Q := by
  obtain ⟨D,hD,small⟩ := drop_pool K (fun _ hx => pending basis p0 cover hx)
  refine ⟨P*D,by rw [map_mul,p0,hD,one_mul],?_⟩
  intro x
  obtain ⟨j,hj⟩ := cover x
  refine ⟨j+1,?_⟩
  have made := Made.scale (P*D^j) (small _ hj)
  have eqn : ev s (P*D) ^ (j+1) * x =
      ev s (P*D^j) * (ev s D * (ev s P ^ j * x)) := by
    rw [map_mul,map_mul,map_pow,mul_pow,pow_succ,pow_succ]
    ring
  rw [eqn]
  exact made

/-- The index set is exactly the dimension of the original special
    algebra. Not a proposed degree, and no scalar price is assumed. -/
theorem lifted (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (ok : Allowed q a) :
    let d := finalPlane q a
    let s := (d.moving q).s
    ∃ (B : Fin (Module.finrank ℂ (d.Special q)) → Track d q) (Q : Param),
      Frame s B ∧ ev (0:ℂ) Q = 1 ∧ Cover s B Q ∧
      ∀ f, blend s B f = 0 → ∀ i, f i = 0 := by
  let d := finalPlane q a
  let s := (d.moving q).s
  let : Module.Finite ℂ (Fibre s) := (final_data hq rad k₀ ok).2.2.2
  obtain ⟨B,basis⟩ := lift_special s
  obtain ⟨P,K,p0,cover⟩ := uniform hq rad k₀ ok
  obtain ⟨Q,q0,hQ⟩ := opened basis p0 cover
  exact ⟨B,Q,basis,q0,hQ,independent (Pencil.track_regular hq rad k₀ a) basis⟩

end Plane.Interior.Spread.FibreBasis
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
