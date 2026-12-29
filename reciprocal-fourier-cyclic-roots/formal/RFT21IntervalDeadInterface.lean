module

public import RFT21IntervalSignInterface
public import RFT21UniversalRowsInterface
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fintype.Card

public section

/- A loop OR coloop at a nonanchor annihilates the whole algebra
   when its target weight is nonzero. This is not a point argument. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Interval
open Minor Cap
open scoped BigOperators Classical

variable {Ω ι : Type} [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
variable {ρ : Finset Ω → ℕ} {A S : Finset Ω}
variable {V : Submodule ℂ (ι → ℂ)} {t : ι → Ω}

variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem zero_dimension (z : (1 : R) = 0) : Module.finrank ℂ R = 0 := by
  have kill (a : R) : a = 0 := by
    calc
      _ = a * 1 := (mul_one _).symm
      _ = 0 := by rw [z,mul_zero]
  let E : R ≃ₗ[ℂ] (Fin 0 → ℂ) :=
    { toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun a => (kill a).symm
      right_inv := fun _ => funext fun i => Fin.elim0 i
      map_add' := fun _ _ => (zero_add _).symm
      map_smul' := fun _ _ => (smul_zero _).symm }
  rw [E.finrank_eq,Module.finrank_pi,Fintype.card_fin]

theorem spike_value (e : ι) (x : ι → R) : (∑ i, spike e i • x i) = x e := by
  rw [Finset.sum_eq_single_of_mem (f:=fun i => spike e i • x i)
    e (Finset.mem_univ _) (fun i _ h => by simp [spike,Cap.pulse,h])]
  simp [spike,Cap.pulse]

theorem loop_slot {x d : ι → R} (h : LinearRows V x d) {e : ι}
    (loop : ∀ v : V, v.val e = 0) : x e = 0 := by
  have off_e : off V (spike e) := by
    intro v
    simp [spike,Cap.pulse,ite_mul,loop v]
  exact (spike_value e x).symm.trans (h.left _ off_e)

omit [DecidableEq ι] in
theorem other_nonzero {w : ι → ℂ} {e o : ι} (ok : Admissible w) (ne : e ≠ o) :
    w e ≠ 0 := by
  have proper : ({e} : Finset ι) ≠ Finset.univ := by
    intro eq
    have m : o ∈ ({e} : Finset ι) := eq.symm ▸ Finset.mem_univ o
    exact ne (Finset.mem_singleton.mp m).symm
  simpa using ok.2 {e} ⟨e,by simp⟩ proper

theorem dead_dimension {w : ι → ℂ} {e o : ι} (ok : Admissible w) (ne : e ≠ o)
    (bad : spike e ∈ V ∨ ∀ v : V, v.val e = 0) :
    Module.finrank ℂ (Coords V o w) = 0 := by
  let h := Universal.rows V o w
  let j := algebraMap ℂ (Coords V o w)
  have z : j (w e) = 0 := by
    change algebraMap ℂ (Coords V o w) (w e) = 0
    rw [← h.rows]
    rcases bad with col | loop
    · have a : Universal.d V o w e = 0 :=
        (spike_value e _).symm.trans (h.linear.right ⟨_,col⟩)
      rw [a,mul_zero]
    · rw [loop_slot h.linear loop,zero_mul]
  apply zero_dimension
  calc
    _ = j (w e * (w e)⁻¹) := by rw [mul_inv_cancel₀ (other_nonzero ok ne),map_one]
    _ = 0 := by rw [map_mul,z,zero_mul]

end Deletion.Interval
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
