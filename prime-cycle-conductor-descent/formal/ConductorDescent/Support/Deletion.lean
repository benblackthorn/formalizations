module

public import ConductorDescent.Statements.CycleLists
import ConductorDescent.Support.Cycles.Reversal
import ConductorDescent.Interval.Primary
import ConductorDescent.Applications.ProjectedEnergy
import ConductorDescent.Boundary.Splitting
import ConductorDescent.SmallNorm.InverseCounts

/-!
# Removing one primary component
-/

public section

namespace ConductorDescent

open Boundary Finset
open scoped Classical

universe u

variable {k q r : ℕ}


theorem delete_mul (k q : ℕ) (x y : ℂ) :
    deletePrimary k q (x * y) = deletePrimary k q x * deletePrimary k q y := by
  simp only [deletePrimary, primaryProjection, mul_pow, star_mul]
  ac_rfl

theorem delete_star (k q : ℕ) (x : ℂ) :
    deletePrimary k q (star x) = star (deletePrimary k q x) := by
  simp only [deletePrimary, primaryProjection, star_mul, star_pow, star_star]
  exact mul_comm _ _

theorem delete_root (q : ℕ) {z : ℂ} (hz : z ∈ roots k) : deletePrimary k q z ∈ roots k :=
  letter_product_star hz (letter_pow hz)

theorem deleted_equal (hk : 0 < k) (qp : q.Prime) (dq : q ∣ k)
    {x z : ℂ} (nx : x ≠ 0) (he : z ^ q = x ^ q) :
    deletePrimary k q z = deletePrimary k q x := by
  obtain ⟨_, _, _, _, _, _, _, _, fixed, _⟩ := projection_preserves_cycles.{0} k q hk qp dq
  have hz : z / x ∈ roots q := by
    change (z / x) ^ q = 1
    rw [div_pow, he, div_self (pow_ne_zero _ nx)]
  have one : deletePrimary k q (z / x) = 1 := by
    rw [deletePrimary, fixed _ hz, star_eq_inv qp.ne_zero hz,
      mul_inv_cancel₀ (letter_ne_zero qp.ne_zero hz)]
  calc
    _ = deletePrimary k q (z / x * x) := by rw [div_mul_cancel₀ _ nx]
    _ = _ := by rw [delete_mul, one, one_mul]

theorem keep_other_prime (hk : 0 < k) (qp : q.Prime) (dq : q ∣ k)
    (rp : r.Prime) (dr : r ∣ k) (ne : r ≠ q) {z : ℂ} (hz : z ∈ roots r) :
    deletePrimary k q z = z := by
  obtain ⟨_, _, decomp, _, _, _, _, kill, _⟩ := projection_preserves_cycles.{0} k q hk qp dq
  let v := k / q ^ k.factorization q
  have dv : r ∣ v := by
    have dv : r ∣ q ^ k.factorization q * v := decomp ▸ dr
    exact (rp.dvd_mul.mp dv).resolve_left fun d =>
      ne (((Nat.dvd_prime qp).mp (rp.dvd_of_dvd_pow d)).resolve_left rp.ne_one)
  rw [deletePrimary, kill z (letter_of_dvd dv hz), star_one, mul_one]

theorem delete_other_cycle (hk : 0 < k) (qp : q.Prime) (dq : q ∣ k)
    (rp : r.Prime) (dr : r ∣ k) (ne : r ≠ q) (x : ℂ) :
    (cycleBag r x).map (deletePrimary k q) = cycleBag r (deletePrimary k q x) := by
  unfold cycleBag rowBag
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  have h : root r ^ i.val ∈ roots r := letter_pow (root_primitive r rp.ne_zero).pow_eq_one
  exact (delete_mul k q _ _).trans (congrArg _ (keep_other_prime hk qp dq rp dr ne h))

theorem delete_cycle (hk : 0 < k) (qp : q.Prime) (dq : q ∣ k)
    {x : ℂ} (nx : x ≠ 0) :
    (cycleBag q x).map (deletePrimary k q) = Multiset.replicate q (deletePrimary k q x) := by
  have h : (cycleBag q x).map (deletePrimary k q) =
      (cycleBag q x).map (fun _ => deletePrimary k q x) :=
    Multiset.map_congr rfl fun _ hz => deleted_equal hk qp dq nx (cycle_power qp hz)
  rw [h, Multiset.map_const', card_cycleBag]

theorem deleted_sum (hk : 0 < k) (qp : q.Prime) (dq : q ∣ k)
    {X : Multiset ℂ} {L : List CycleData} (h : Decomposes k X L) :
    (X.map (deletePrimary k q)).sum = q * (imagesAt k q L).sum := by
  induction L generalizing X with
  | nil => simp [h.2, imagesAt]
  | cons c L ih =>
    obtain ⟨rp, dr, hx, Y, rfl, tail⟩ := Decomposes.cons_iff.mp h
    rw [Multiset.map_add, Multiset.sum_add, ih tail]
    by_cases eq : c.1 = q
    · rw [eq, delete_cycle hk qp dq (letter_ne_zero hk.ne' hx)]
      simp [imagesAt, eq, nsmul_eq_mul, mul_add]
    · rw [delete_other_cycle hk qp dq rp dr eq, cycle_sum rp]
      simp [imagesAt, eq]

private theorem delete_conj (x : ℂ) :
    deletePrimary k q (starRingEnd ℂ x) = starRingEnd ℂ (deletePrimary k q x) :=
  delete_star k q x

private theorem inverse_images (L : List CycleData) :
    imagesAt k q (L.map conjugateCycle) = (imagesAt k q L).map star := by
  induction L with
  | nil => simp [imagesAt]
  | cons c L ih =>
    by_cases h : c.1 = q <;>
      simp [imagesAt, conjugateCycle, h, delete_conj] at ih ⊢ <;>
        exact ih

theorem delete_lag {G : Type u} [Group G] [Fintype G] (A B : G → ℂ) (t : G) :
    (rowBag (correctedList A B t)).map (deletePrimary k q) =
      rowBag (correctedList (deletePrimary k q ∘ A) (deletePrimary k q ∘ B) t) := by
  rw [rowBag, rowBag, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  have one : deletePrimary k q 1 = 1 := by simp [deletePrimary, primaryProjection]
  rcases i with (_ | _) | (_ | _) <;>
    simp [correctedList, completedRow, one, delete_mul, delete_conj]

theorem deletion_energy :
  ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G] (k q : ℕ),
    1 < k → Odd k → q.Prime → q ∣ k → ∀ A B : G → ℂ, IsRow k A → IsRow k B →
    ∀ L, LagLists k A B L →
      let f := deletePrimary k q
      let η := Finset.univ.erase (1 : G)
      (∀ t ∈ η, ∀ c ∈ L t, c.1 = q → ∀ z ∈ cycleBag c.1 c.2, f z = f c.2) ∧
      ((‖rowSum (f ∘ A)‖ ^ 2 + ‖rowSum (f ∘ B)‖ ^ 2 : ℝ) : ℂ) =
        2 + q * ∑ t ∈ η, (imagesAt k q (L t)).sum ∧
      (Odd (Fintype.card G) →
        ∃ M, LagLists k A B M ∧ Even (∑ t ∈ η, (imagesAt k q (M t)).card) ∧
          ∀ t ∈ η, imagesAt k q (M t⁻¹) = (imagesAt k q (M t)).map star) := by
  intro G gr fint dec k q hk _ qp dq A B ha hb L lists f η
  have pk : 0 < k := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro t ht c hc eq z hz
    have nx := letter_ne_zero pk.ne' ((lists t (mem_erase.mp ht).1).1 c hc).2.2
    rw [eq] at hz
    exact deleted_equal pk qp dq nx (cycle_power qp hz)
  · have a : IsRow k (f ∘ A) := fun x => delete_root q (ha x)
    have b : IsRow k (f ∘ B) := fun x => delete_root q (hb x)
    have e := projected_identity pk a b 1
    simp only [pow_one, Multiset.map_id', Complex.ofReal_sub, Complex.ofReal_ofNat] at e
    rw [add_comm (2 : ℂ), ← sub_eq_iff_eq_add, ← e, mul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [← delete_lag]
    exact deleted_sum pk qp dq (lists t (mem_erase.mp ht).1)
  intro odd
  obtain ⟨M, m1, lm, opp⟩ := paired_lists odd (fun t ht => (lists t ht).cycles)
  have inv (t : G) : imagesAt k q (M t⁻¹) = (imagesAt k q (M t)).map star :=
    (congrArg (imagesAt k q) (opp t)).trans (inverse_images _)
  refine ⟨M, lm, ?_, fun t _ => inv t⟩
  let n (t : G) := (imagesAt k q (M t)).card
  have zero : n 1 = 0 := by simp [n, m1, imagesAt]
  have same (t : G) : n t⁻¹ = n t := by simp only [n, inv, Multiset.card_map]
  have he := SmallNorm.even_inverse odd n zero same
  rw [← Finset.add_sum_erase _ n (mem_univ 1), zero, zero_add] at he
  exact even_iff_two_dvd.mpr he

theorem deletion_energy_statement : DeletionEnergy.{u} := deletion_energy

end ConductorDescent
