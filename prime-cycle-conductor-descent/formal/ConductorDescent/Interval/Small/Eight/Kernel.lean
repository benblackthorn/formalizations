module

public import ConductorDescent.Interval.DyadicGroup
import Mathlib.GroupTheory.Sylow

/-!
# An involution giving a Klein quotient in every noncyclic group of order eight
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G]


private theorem four (size : Fintype.card G = 8) (nc : ¬ IsCyclic G) (x : G) :
    x ^ 4 = 1 := by
  have dvd : orderOf x ∣ 8 := size ▸ orderOf_dvd_card
  have lt : orderOf x ≠ 8 := fun e => nc (isCyclic_of_orderOf_eq_card x
    (by rw [Nat.card_eq_fintype_card, size, e]))
  have bd := Nat.le_of_dvd (by decide : 0 < 8) dvd
  exact orderOf_dvd_iff_pow_eq_one.mp ((by decide :
    ∀ i : Fin 9, i.val ∣ 8 → i.val ≠ 8 → i.val ∣ 4) ⟨orderOf x,Nat.lt_succ_of_le bd⟩ dvd lt)

private theorem squares (size : Fintype.card G = 8) (nc : ¬ IsCyclic G)
    {g : G} (hg : orderOf g = 4) (x : G) : x ^ 2 ∈ Subgroup.zpowers (g ^ 2) := by
  have eq := (Subgroup.zpowers g).index_mul_card
  rw [Nat.card_zpowers,hg,Nat.card_eq_fintype_card,size] at eq
  have hit := Subgroup.sq_mem_of_index_two
    (H := Subgroup.zpowers g) (by omega) x
  obtain ⟨i,_,hi⟩ := mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hit)
  have dv : 4 ∣ i * 2 := by
    rw [← hg, orderOf_dvd_iff_pow_eq_one, pow_mul, hi, ← pow_mul]
    exact four size nc x
  obtain ⟨j,rfl⟩ : 2 ∣ i := by omega
  rw [← hi, pow_mul]
  exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _

private theorem choose (size : Fintype.card G = 8) :
    ∃ h : G, orderOf h = 2 ∧ (¬ IsCyclic G → ∀ x : G, x ^ 2 ∈ Subgroup.zpowers h) := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨h,hh⟩ := exists_prime_orderOf_dvd_card (G := G) 2 (by rw [size]; decide)
  by_cases nc : IsCyclic G
  · exact ⟨h,hh,fun ne => (ne nc).elim⟩
  by_cases has : ∃ g : G, orderOf g = 4
  · obtain ⟨g,hg⟩ := has
    refine ⟨g ^ 2,?_,fun _ => squares size nc hg⟩
    rw [orderOf_pow' g (by decide : 2 ≠ 0), hg]
    decide
  refine ⟨h,hh,fun _ x => ?_⟩
  have dvd := orderOf_dvd_of_pow_eq_one (four size nc x)
  have bd := Nat.le_of_dvd (by decide : 0 < 4) dvd
  have order : orderOf x ∣ 2 := (by decide :
    ∀ i : Fin 5, i.val ∣ 4 → i.val ≠ 4 → i.val ∣ 2)
      ⟨orderOf x, Nat.lt_succ_of_le bd⟩ dvd (fun e => has ⟨_, e⟩)
  rw [orderOf_dvd_iff_pow_eq_one.mp order]
  exact Subgroup.one_mem _

/-- The quotient has exponent two whenever the original group is not cyclic. -/
theorem quotient (size : Fintype.card G = 8) :
    ∃ (Q : Type u) (_ : CommGroup Q) (_ : Fintype Q) (π : G →* Q),
      Function.Surjective π ∧ Fintype.card Q = 4 ∧ (¬ IsCyclic G → ∀ y : Q, y * y = 1) := by
  obtain ⟨h,hh,sqmem⟩ := choose size
  let H := Subgroup.zpowers h
  have normal : H.Normal := by
    constructor
    intro x hx g
    by_cases cyc : IsCyclic G
    · rw [@mul_comm G IsCyclic.commGroup.toCommMagma g x, mul_inv_cancel_right]
      exact hx
    have id : g * x * g⁻¹ = (g*x)^2 * x⁻¹ * (g^2)⁻¹ := by
      rw [sq, ← mul_assoc (g*x) g x, mul_inv_cancel_right, sq, mul_inv_rev,
        ← mul_assoc, mul_inv_cancel_right]
    rw [id]
    exact H.mul_mem (H.mul_mem (sqmem cyc _) (H.inv_mem hx)) (H.inv_mem (sqmem cyc _))
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  have card : Nat.card (G ⧸ H) = 2 ^ 2 := by
    have eq := H.card_eq_card_quotient_mul_card_subgroup
    rw [show Nat.card H = 2 from (Nat.card_zpowers h).trans hh, Nat.card_eq_fintype_card,
      size] at eq
    omega
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : CommGroup (G ⧸ H) := IsPGroup.commGroupOfCardEqPrimeSq card
  refine ⟨G ⧸ H,inferInstance,inferInstance,QuotientGroup.mk' H,
    QuotientGroup.mk'_surjective H,by rwa [← Nat.card_eq_fintype_card],?_⟩
  intro nc y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective H y
  rw [← map_mul, ← sq]
  exact (QuotientGroup.eq_one_iff _).mpr (sqmem nc _)

end ConductorDescent.Interval.Small.EightSites
