module

public import ConductorDescent.Boundary.Shortage
import ConductorDescent.Interval.SevenCompletion

/-!
# Entries separated on both powers

Among the entries of a vanishing list on a translate of the
fifteenth roots, mark some occurrences that remain distinct both
on cubing and on taking fifth powers. Each cycle can supply at
most one such occurrence.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {X : Multiset ℂ} {U : Finset ℂ}

private theorem marked_fraction (split : Cycles 15 X)
    (cube : Set.InjOn (fun z : ℂ => z ^ 3) U) (fifth : Set.InjOn (fun z : ℂ => z ^ 5) U) :
    3 * (X.filter (· ∈ U)).card ≤ X.card := by
  induction split with
  | nil => simp
  | @cons p a pp pd ha Y _ ih =>
    have choice := pp.dvd_mul.mp (show p ∣ 3 * 5 from pd)
    have alt : p = 3 ∨ p = 5 := choice.imp ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp)
      ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp)
    have inj : Set.InjOn (fun z : ℂ => z ^ p) U := by
      rcases alt with rfl | rfl
      exacts [cube, fifth]
    let Z := (cycleBag p a).filter (· ∈ U)
    have small : Z.card ≤ 1 := by
      have nd : (cycleBag p a).Nodup :=
        Multiset.Nodup.map (cycle_entry_injective pp (letter_ne_zero (by decide : 15 ≠ 0) ha))
          univ.nodup
      rw [← Multiset.toFinset_card_of_nodup (nd.filter _)]
      apply card_le_one.mpr
      intro z hz w hw
      obtain ⟨h, h'⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)
      obtain ⟨s, s'⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hw)
      exact inj h' s' ((cycle_power pp h).trans (cycle_power pp s).symm)
    rw [Multiset.filter_add, Multiset.card_add, Multiset.card_add, card_cycleBag]
    change 3 * (Z.card + _) ≤ _
    omega

private theorem marked_subset (split : Cycles 15 X) (sub : U.val ≤ X)
    (cube : Set.InjOn (fun z : ℂ => z ^ 3) U) (fifth : Set.InjOn (fun z : ℂ => z ^ 5) U) :
    3 * U.card ≤ X.card := by
  have le : U.val ≤ X.filter (· ∈ U) := by
    apply (Multiset.le_iff_subset U.nodup).mpr
    exact fun _ hz => Multiset.mem_filter.mpr ⟨Multiset.mem_of_le sub hz, hz⟩
  exact (Nat.mul_le_mul_left 3 (Multiset.card_le_card le)).trans
    (marked_fraction split cube fifth)

theorem separated_fraction {I : Type*} {S T : Finset I} (sub : T ⊆ S) (R : I → ℂ)
    (nz : ∀ i, R i ≠ 0) (same : ∀ i ∈ S, ∀ j ∈ S, R i ^ 15 = R j ^ 15)
    (zero : ∑ i ∈ S, R i = 0) (left : Set.InjOn (fun i => R i ^ 3) T)
    (right : Set.InjOn (fun i => R i ^ 5) T) : 3 * T.card ≤ S.card := by
  rcases S.eq_empty_or_nonempty with nil | ⟨a, ha⟩
  · have h := card_le_card sub
    rw [nil, card_empty] at h ⊢
    omega
  let f := fun i => R i / R a
  have ok : AllLetters 15 (S.val.map f) := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hz
    change (R i / R a) ^ 15 = 1
    rw [div_pow, same i hi a ha, div_self (pow_ne_zero _ (nz a))]
  have van : (S.val.map f).sum = 0 := by
    change (∑ i ∈ S, R i / R a) = 0
    simp only [div_eq_mul_inv, ← sum_mul, zero, zero_mul]
  have separated {p : ℕ} (orig : Set.InjOn (fun i => R i ^ p) T) :
      Set.InjOn (fun i => f i ^ p) T := by
    intro i hi j hj eq
    simp only [f, div_pow] at eq
    exact orig hi hj ((div_left_inj₀ (pow_ne_zero _ (nz a))).mp eq)
  have inj : Set.InjOn f T := fun _ hi _ hj eq => separated left hi hj (congrArg (· ^ 3) eq)
  have lift {p : ℕ} (orig : Set.InjOn (fun i => R i ^ p) T) :
      Set.InjOn (fun z : ℂ => z ^ p) (T.image f) := by
    intro z hz w hw eq
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
    exact congrArg f (separated orig hi hj eq)
  have inc : (T.image f).val ≤ S.val.map f := by
    apply (Multiset.le_iff_subset (T.image f).nodup).mpr
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact Multiset.mem_map_of_mem _ (sub hi)
  have bound := marked_subset (Interval.Triangles.fifteen_split ok van) inc
    (lift left) (lift right)
  rwa [card_image_of_injOn inj, Multiset.card_map] at bound

end ConductorDescent.SmallNorm
