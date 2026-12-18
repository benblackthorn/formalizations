module

public import ConductorDescent.Further.Range.Separate
import ConductorDescent.SmallNorm.IntegralSums
import ConductorDescent.Applications.ProjectedEnergy
import Mathlib.Tactic.LinearCombination

/-!
# An energy obstruction to an isolated one

If the two projected sums are a and b = 1 + q w, the numbers
a, a, b+1 and q² copies of w have total squared modulus six.
The integral sum bound forces w to vanish as soon as q ≥ 3.
-/

public section

namespace ConductorDescent.Further.Range

open Boundary ConductorDescent.Interval

universe u

variable {k p q r h : ℕ} {G : Type u} {A B : G → ℂ} {X Y : Multiset ℂ}

open Finset

variable {d j : ℕ} {S T F : Finset ℂ}

theorem integral_gap (hk : 0 < k) (lo : 3 ≤ q) {a b w : ℂ}
    (ha : a ∈ AddSubgroup.closure (roots k)) (hb : b ∈ AddSubgroup.closure (roots k))
    (hw : w ∈ AddSubgroup.closure (roots k)) (nz : w ≠ 0)
    (eq : b = 1 + q * w) (total : a * star a + b * star b = 2) : False := by
  let z : Fin (q * q) ⊕ Bool ⊕ Unit → ℂ :=
    Sum.elim (fun _ => w) (Sum.elim (fun _ => a) (fun _ => b + 1))
  have mem (i) : z i ∈ AddSubgroup.closure (roots k) := by
    rcases i with i | i | i
    · exact hw
    · exact ha
    exact AddSubgroup.add_mem _ hb (AddSubgroup.subset_closure (one_pow k))
  have energy : ∑ i, z i * star (z i) = ((6 : ℕ) : ℂ) := by
    simp only [Fintype.sum_sum_type, z, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ,
      Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one, star_add, star_one]
    rw [eq, star_add, star_one, star_mul, star_natCast] at total ⊢
    linear_combination 2 * total
  have le := SmallNorm.support_bound hk z mem energy
  have sub : (univ : Finset (Fin (q * q))).card ≤ (univ.filter fun i => z i ≠ 0).card :=
    card_le_card_of_injOn Sum.inl (fun _ _ => mem_filter.mpr ⟨mem_univ _, nz⟩)
      Sum.inl_injective.injOn
  rw [card_univ, Fintype.card_fin] at sub
  have := Nat.mul_le_mul lo lo
  omega

variable [Group G] [Fintype G]

theorem powered_identity (hk : 0 < k) (ha : IsRow k A) (hb : IsRow k B) (cop : q.Coprime r)
    (lags : ∀ t : G, t ≠ 1 → Uniform k r (rowBag (correctedList A B t))) :
    let a := rowSum (fun x => A x ^ q)
    let b := rowSum (fun x => B x ^ q)
    a * star a + b * star b = 2 := by
  classical
  have vanish (t : G) (ht : t ∈ univ.erase 1) :
      ((rowBag (correctedList A B t)).map (· ^ q)).sum = 0 :=
    (lags t (mem_erase.mp ht).1).powered fun _ _ _ e => e.symm ▸ cop
  have ident := projected_identity hk ha hb q
  rw [sum_eq_zero vanish, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_ofNat] at ident
  intro a b
  rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  exact sub_eq_zero.mp ident.symm


end ConductorDescent.Further.Range
