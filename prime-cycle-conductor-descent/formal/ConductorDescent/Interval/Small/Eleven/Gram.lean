module

public import ConductorDescent.Interval.Small.Eleven.GramPositivity
import ConductorDescent.Applications.ProjectedEnergy

/-!
# A common diagonal bound for every conjugate
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {n : ℕ} {W : G → ℂ}


theorem combine (X Y W f : G → ℂ)
    (eq : ∀ t, X t + Y t = (if t = 1 then 24 else 0) + (q : ℂ) * W t) :
    form X f + form Y f = 24 * square f + (q : ℂ) * form W f := by
  unfold form
  simp only [← sum_add_distrib,← mul_add,eq]
  simp only [mul_add,sum_add_distrib,inv_mul_eq_one,
    mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  unfold square
  simp_rw [mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i _
    ring
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem Wave.positive (h : Wave k q A B W) (cop : n.Coprime k) :
    Positive (fun t => W t ^ n) := by
  let C (x : G) := A x ^ (q*n)
  let D (x : G) := B x ^ (q*n)
  have ca : IsRow k C := fun x => letter_pow (h.pair.1 x)
  have cb : IsRow k D := fun x => letter_pow (h.pair.2.1 x)
  intro f
  have eq := combine (q := q) (fun t => 1 + autocorrelation C t)
    (fun t => 1 + autocorrelation D t) (fun t => W t ^ n) f (by
      intro t
      by_cases ht : t = 1
      · rw [ht,diag h.odd.pos.ne' ca,diag h.odd.pos.ne' cb,h.size,h.zero,
          zero_pow (h.npos cop).ne',ite_eq_left rfl]
        norm_num
      rw [ite_eq_right ht,zero_add,← h.transfer cop ht,powered_lag]
      unfold C D
      ring)
  have pos := add_nonneg (auto_nonneg C f) (auto_nonneg D f)
  rw [← Complex.add_re,eq] at pos
  have l : 0 ≤ 24 * (square f).re + (q : ℝ) * (form (fun t => W t ^ n) f).re := by
    simpa [Complex.mul_re] using pos
  have big : (11 : ℝ) ≤ q := by exact_mod_cast h.large
  have lo := square_nonneg f
  nlinarith [mul_nonneg (sub_nonneg.mpr big) lo]

end ConductorDescent.Interval.Small.ElevenSites
