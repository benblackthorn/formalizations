module

import ConductorDescent.Interval.Small.Eleven.Moment
public import ConductorDescent.Interval.Small.Eleven.Overlaps

/-!
# The signed cubic sum on nonvanishing products
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {n : ℕ} {W : G → ℂ}


/-- Cubic term in the wave form for the ordered pair of sites (x,y). -/
@[expose]
noncomputable def triple (W : G → ℂ) (x y : G) := W x * star (W y) * W (x⁻¹*y)

theorem Wave.triple (h : Wave k q A B W) {x y : G}
    (a : x ∈ live W) (b : y ∈ line (live W) x) :
    ElevenSites.triple W x y ∈ roots k := by
  obtain ⟨i,j⟩ := mem_filter.mp b
  have ok {u : G} (hu : u ∈ live W) := (h.term u).resolve_left (member.mp hu)
  have left := letter_product_star (ok a) (ok i)
  change (W x * star (W y) * W (x⁻¹*y)) ^ k = 1
  rw [mul_pow,show (W x * star (W y)) ^ k = 1 from left,
    show W (x⁻¹*y) ^ k = 1 from ok j,one_mul]

theorem Wave.energy (h : Wave k q A B W) (hn : 0 < n) :
    square (fun t => W t ^ n) = ((live W).card : ℂ) := by
  have term (x : G) : W x ^ n * star (W x ^ n) = if W x ≠ 0 then 1 else 0 := by
    rcases h.term x with e | e
    · simp [e,zero_pow hn.ne']
    have nz := letter_ne_zero h.odd.pos.ne' e
    rw [star_eq_inv h.odd.pos.ne' (letter_pow e),mul_inv_cancel₀ (pow_ne_zero _ nz),
      ite_eq_left nz]
  rw [square,live,card_filter,Nat.cast_sum]
  simp only [term,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem restricted (W : G → ℂ) (hn : 0 < n) :
    form (fun t => W t ^ n) (fun t => W t ^ n) =
      ∑ x ∈ live W, ∑ y ∈ line (live W) x, triple W x y ^ n := by
  unfold form
  simp only [triple,mul_pow,star_pow]
  symm
  refine Eq.trans (sum_congr rfl fun x _ => sum_subset (subset_univ (line (live W) x))
    (fun y _ miss => ?_)) ?_
  · by_cases e : W y = 0
    · simp [e,zero_pow hn.ne']
    have z : W (x⁻¹*y) = 0 := Classical.byContradiction fun u =>
      miss (mem_filter.mpr ⟨member.mpr e,member.mpr u⟩)
    rw [z,zero_pow hn.ne',mul_zero]
  apply sum_subset (subset_univ _)
  intro x _ miss
  have e : W x = 0 := Classical.byContradiction fun u => miss (member.mpr u)
  simp [e,zero_pow hn.ne']

theorem Wave.estimate (h : Wave k q A B W) (cop : n.Coprime k) :
    42 * ((live W).card : ℝ) - 216 ≤
      11 * (∑ x ∈ live W, ∑ y ∈ line (live W) x, ElevenSites.triple W x y ^ n).re := by
  have bound := positive_bound (h.positive cop)
    (by rw [h.zero,zero_pow (h.npos cop).ne']) (fun x => by rw [h.inverse,star_pow])
  rwa [h.energy (h.npos cop),Complex.natCast_re,restricted W (h.npos cop)] at bound

end ConductorDescent.Interval.Small.ElevenSites
