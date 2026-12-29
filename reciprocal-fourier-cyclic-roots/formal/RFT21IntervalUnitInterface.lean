module

public import RFT21IntervalDeadInterface
public import RFT21ParameterFibreInterface
public import RFT21UniversalMapsInterface

public section

/- With just the retained mark, the loop gives the zero algebra.
   Otherwise X_o=1 and D_o=0 give the coefficient field itself. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Interval
open Minor Cap
open scoped BigOperators Classical

variable {Ω ι : Type} [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
variable {ρ : Finset Ω → ℕ} {A S : Finset Ω}
variable {V : Submodule ℂ (ι → ℂ)} {t : ι → Ω}

theorem one_dimension : Module.finrank ℂ ℂ = 1 := by
  let E : ℂ ≃ₗ[ℂ] (Fin 1 → ℂ) :=
    { toFun := fun c _ => c
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := by
        intro f
        funext i
        exact congrArg f (show (0 : Fin 1) = i from Subsingleton.elim _ _)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [E.finrank_eq,Module.finrank_pi,Fintype.card_fin]

variable {o : ι} {w : ι → ℂ}

omit [DecidableEq ι] in
theorem unique_sum {M : Type} [AddCommMonoid M] (only_o : ∀ i, i = o) (f : ι → M) :
    (∑ i, f i) = f o :=
  Finset.sum_eq_single_of_mem o (Finset.mem_univ _) (fun i _ h => (h (only_o i)).elim)

omit [DecidableEq ι] in
theorem singleton_iso (ok : Admissible w) (only_o : ∀ i, i = o)
    (live : ∃ v : V, v.val o ≠ 0) : Nonempty (Coords V o w ≃ₐ[ℂ] ℂ) := by
  have wo : w o = 0 := (unique_sum only_o w).symm.trans ok.1
  obtain ⟨v,hv⟩ := Minor.normalize live
  have graph : Graph V o w (fun _ => (1 : ℂ)) (fun _ => (0 : ℂ)) := by
    refine ⟨⟨?_,?_⟩,rfl,?_⟩
    · intro c hc
      have h := hc v
      rw [unique_sum only_o,hv,mul_one] at h
      rw [unique_sum only_o,h,zero_smul]
    · intro z
      simp
    · intro i
      rw [only_o i,wo,map_zero,mul_zero]
  let f : Coords V o w →ₐ[ℂ] ℂ := Universal.lift graph
  let g := Parameter.constants (Coords V o w)
  have h := Universal.rows V o w
  have opp : Universal.d V o w o = 0 := by
    have a := h.rows o
    rwa [wo,map_zero,h.anchor,one_mul] at a
  have idf : f.comp g = AlgHom.id ℂ ℂ := by
    apply AlgHom.ext
    exact fun c => f.commutes c
  have idg : g.comp f = AlgHom.id ℂ (Coords V o w) := by
    apply Universal.same
    · exact fun c => (g.comp f).commutes c
    · intro i
      change g (Universal.lift graph (Universal.x V o w i)) = Universal.x V o w i
      rw [Universal.lift_x,map_one,only_o i,h.anchor]
    · intro i
      change g (Universal.lift graph (Universal.d V o w i)) = Universal.d V o w i
      rw [Universal.lift_d,map_zero,only_o i,opp]
  exact ⟨AlgEquiv.ofAlgHom f g idf idg⟩

theorem singleton_zero (w : ι → ℂ) (loop : ∀ v : V, v.val o = 0) :
    Module.finrank ℂ (Coords V o w) = 0 := by
  have h := Universal.rows V o w
  exact zero_dimension (h.anchor.symm.trans (loop_slot h.linear loop))

end Deletion.Interval
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
