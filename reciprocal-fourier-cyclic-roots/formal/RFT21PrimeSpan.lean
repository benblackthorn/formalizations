module

import RFT21PrimeEliminate
public import RFT21CapCoordinates
public import RFT21PrimeAddress
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin

public section

/- Exact labels: first all selected positive characters, then the
   missing time positions. The cardinality-zero arrays are allowed. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Prime
open Cap Module
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem interpolate (hp : (Fintype.card G).Prime) {k : ℕ}
    (χ : Fin k → AddChar G ℂ) (hc : Function.Injective χ)
    (g : Fin k → G) (hg : Function.Injective g) (w : Fin k → ℂ) :
    ∃ v : Fin k → ℂ, ∀ j, (∑ s, χ s (g j) * v s) = w j := by
  let : Fact (Fintype.card G).Prime := ⟨hp⟩
  obtain ⟨ζ,a,b,root,ha,small,hn,entry⟩ := positive G hp
  let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun j s => χ s (g j)
  have inj : Function.Injective M.mulVec := by
    intro v t e
    apply sub_eq_zero.mp
    apply square_zero root (a ∘ χ) (b ∘ g) (ha.comp hc)
      (fun j => small (χ j)) (hn.comp hg)
    intro j
    have dot : (∑ s, χ s (g j) * v s) = ∑ s, χ s (g j) * t s := congrFun e j
    simp only [entry] at dot
    simp only [Function.comp_apply,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr dot
  have onto : Function.Surjective M.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr (Matrix.mulVec_injective_iff_isUnit.mp inj)
  obtain ⟨v,hv⟩ := onto w
  exact ⟨v,fun j => congrFun hv j⟩

theorem frequency (χ : AddChar G ℂ) (g : G) :
    literal G (.inr χ) (pulse G g) = χ g := by
  change (∑ x : G, χ x • time G x) (pulse G g) = _
  rw [sum_action]
  simp [pulse,mul_ite]

theorem spanning (hp : (Fintype.card G).Prime) (J : Finset (Address G))
    (hJ : J.card = Fintype.card G) : block (literal G) J = ⊤ := by
  let k := J.toRight.card
  let C := (Finset.univ : Finset G) \ J.toLeft
  have size : Fintype.card ↥C = k := by
    have split := Finset.card_toLeft_add_card_toRight (u:=J)
    unfold C k
    rw [Fintype.card_coe,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ]
    omega
  let left : Fin k ≃ ↥C := (Fintype.equivFinOfCardEq size).symm
  let right : Fin k ≃ ↥(J.toRight) :=
    (Fintype.equivFinOfCardEq (show Fintype.card ↥(J.toRight) = k from
      Fintype.card_coe _)).symm
  let g (j : Fin k) := (left j).val
  let χ (s : Fin k) := (right s).val
  have distinctG : Function.Injective g := fun _ _ h => left.injective (Subtype.ext h)
  have distinctC : Function.Injective χ := fun _ _ h => right.injective (Subtype.ext h)
  apply top_unique
  intro f _
  obtain ⟨v,hv⟩ := interpolate G hp χ distinctC g distinctG (fun j => f (pulse G (g j)))
  let W := block (literal G) J
  have site (l : Address G) (hl : l ∈ J) : literal G l ∈ W := by
    unfold W block
    exact Submodule.subset_span ⟨l,hl,rfl⟩
  let R : Test G := ∑ s, v s • literal G (.inr (χ s))
  have inR : R ∈ W := by
    apply W.sum_mem
    intro s _
    apply W.smul_mem
    exact site (.inr (χ s)) (Finset.mem_toRight.mp (right s).property)
  have matchAt (j : Fin k) : R (pulse G (g j)) = f (pulse G (g j)) := by
    let read : Test G →ₗ[ℂ] ℂ :=
      { toFun := fun t => t (pulse G (g j))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change read (∑ s, v s • literal G (.inr (χ s))) = _
    rw [map_sum,← hv j]
    apply Finset.sum_congr rfl
    intro s _
    change v s * literal G (.inr (χ s)) (pulse G (g j)) = _
    rw [frequency,mul_comm]
  have inRest : f - R ∈ W := by
    rw [← reconstruction G (f - R)]
    apply W.sum_mem
    intro t _
    by_cases ht : t ∈ J.toLeft
    · apply W.smul_mem
      exact site (.inl t) (Finset.mem_toLeft.mp ht)
    · have ct : t ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ht⟩
      obtain ⟨j,hj⟩ := left.surjective ⟨t,ct⟩
      have eq : g j = t := congrArg Subtype.val hj
      have same := matchAt j
      rw [eq] at same
      have z : (f - R) (pulse G t) = 0 := sub_eq_zero.mpr same.symm
      rw [z,zero_smul]
      exact W.zero_mem
  simpa only [sub_add_cancel] using W.add_mem inRest inR

end Prime
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
