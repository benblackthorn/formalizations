module

public import Cyc22ReversePaleyCompleted
public import Cyc22DigitsLabelCentralFlatStencil

/-! The two complex periods have sum minus one and are genuinely distinct. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror
open CentralFold

attribute [local instance] primeFact

/-- Wave sum on a subset at twice the selected frequency. -/
noncomputable abbrev amount (q : C22ProjectiveRoot) (k : F) (T : Keys) : ℂ :=
  ∑ x ∈ T, phase q (2*k) x

theorem twice_live {k : F} (hk : k ≠ 0) : 2*k ≠ 0 :=
  mul_ne_zero (show (2 : F) ≠ 0 by decide) hk

theorem amount_sum (q : C22ProjectiveRoot) {k : F} (hk : k ≠ 0) :
    amount q k P + amount q k N = -1 := by
  have hv : (∑ x : F, phase q (2*k) x) = 0 := by
    simpa using phase_sum q (twice_live hk) 1
  have h := Finset.sum_erase_add Finset.univ (phase q (2*k)) (Finset.mem_univ (0:F))
  rw [phase_zero,hv,← split_classes.2,Finset.sum_union split_classes.1] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Sum of the individual position indicators on the chosen set. -/
@[expose] def dots (T : Keys) : CoeffRow := ∑ x ∈ T, spot x

theorem dots_at (T : Keys) (x : F) : dots T x = if x ∈ T then 1 else 0 := by
  simp [dots,Finset.sum_apply,spot]

theorem dots_mass (T : Keys) : massAt (dots T) = (T.card : ℤ) := by
  simp [massAt,dots,map_sum,pair_spot]

theorem dots_cost (q : C22ProjectiveRoot) (k : F) (T : Keys) :
    priceAt q (2*k) (dots T) = amount q k T := by
  simp only [priceAt,dots,map_sum,pair_spot,amount,phase,SevenField.FiveSide.chi]

theorem amount_ne (q : C22ProjectiveRoot) {k : F} (hk : k ≠ 0) :
    amount q k P ≠ amount q k N := by
  intro h
  have he : massAt (dots P) = massAt (dots N) := by rw [dots_mass,dots_mass,counts.1,counts.2]
  have hh := (price_exact q (twice_live hk) he).mp
    (by rw [dots_cost,dots_cost,h])
  have j := congrFun hh 1
  have hp : (1 : F) ∈ P := by simp [P]
  have hn := Finset.disjoint_left.mp split_classes.1 hp
  rw [dots_at,dots_at,ite_eq_left hp,ite_eq_right hn] at j
  exact one_ne_zero j

theorem period_amount (q : C22ProjectiveRoot) {u k : F} {T : Keys}
    (hu : u ≠ 0) (ht : T.card = 5)
    (h : ∀ x ∈ P, u*x ∈ T) : period q k u = amount q k T := by
  have hi : Function.Injective (fun x : F => u*x) := fun _ _ e => mul_left_cancel₀ hu e
  have he : P.image (fun x => u*x) = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact h x hx
    rw [Finset.card_image_of_injective _ hi,ht,counts.1]
  unfold amount
  rw [← he,Finset.sum_image hi.injOn]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
