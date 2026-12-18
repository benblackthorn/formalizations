module

public import ConductorDescent.Interval.GramKernel

/-!
# Transversals supply the required integral weight

Use one representative per left coset. Summing the corresponding
indicator rows gives a vector of mass exactly the size of the support.
This construction needs no normality of the component subgroup.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {G : Type u} [Group G] (H : Subgroup G)

private theorem coset_bijection :
    Function.Bijective (fun x : (G ⧸ H) × H => x.1.out * x.2.val) := by
  have lift (r : G ⧸ H) (i : H) : ((r.out * i.val : G) : G ⧸ H) = r :=
    (QuotientGroup.mk_mul_of_mem _ i.property).trans (Quotient.out_eq' r)
  constructor
  · rintro ⟨r, i⟩ ⟨s, j⟩ e
    change r.out * i.val = s.out * j.val at e
    have same : r = s := by rw [← lift r i, e, lift]
    subst s
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
  · intro g
    let r : G ⧸ H := g
    have mem : r.out⁻¹ * g ∈ H := QuotientGroup.eq.mp (Quotient.out_eq' r)
    exact ⟨⟨r, ⟨_, mem⟩⟩, mul_inv_cancel_left _ _⟩

variable [Fintype G]

/-- The sum of indicator rows over one transversal. -/
@[expose]
noncomputable def weight (S : Finset G) (i : H) : ℕ :=
  ∑ r : G ⧸ H, Boundary.Projection.mark S (r.out * i.val)

theorem weight_sum (S : Finset G) : ∑ i, weight H S i = S.card := by
  have total := Fintype.sum_bijective _ (coset_bijection H)
    (fun x => Boundary.Projection.mark S (x.1.out * x.2.val))
    (Boundary.Projection.mark S) (fun _ => rfl)
  rw [Fintype.sum_prod_type, flag_mass, sum_comm] at total
  exact total

theorem weight_kills (S : Finset G) (x : V H)
    (kill : ∀ g, combination (fun i : H => i.val) S x g = 0) :
    read (weight H S) x = 0 := by
  change ∑ i, x i * weight H S i = 0
  simp only [weight, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  exact sum_eq_zero (fun r _ => kill r.out)

end ConductorDescent.Interval.Gram
