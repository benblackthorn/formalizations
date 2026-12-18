module

public import ConductorDescent.Interval.Small.Eleven.Form

/-!
# The integral constraints from the trivial and nontrivial characters
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
open scoped Fin.CommRing

variable {D : ℕ} [NeZero D]
variable {W : G → ℂ} {g : Fin 11 ≃ G}
variable {C : Grid D} {e : Word D} {j b : Fin D}


/-- Sum the grid correlations sampled at the time and exponent multiples a and b. -/
@[expose]
noncomputable def score (C : Grid D) (e : Word D) (b : Fin D) (a : Fin 11) : ℤ :=
  ∑ t, sample C (a*t) b (e t)

theorem combine_scores (C : Grid D) (e : Word D) (b : Fin D) (a : Fin 11) :
    ∑ j, response C e j b a = (D : ℂ) * score C e b a := by
  rw [score,Int.cast_sum,mul_sum]
  unfold response
  rw [sum_comm]
  exact sum_congr rfl fun t _ => weighted C (a*t) b (e t)

theorem Wave.null_score (h : Wave k q A B W) (code : Encodes g e W) (bal : Balanced C)
    (unit : b.val.Coprime D) : score C e b 0 = 0 := by
  have z : ∑ j, response C e j b 0 = 0 := by
    refine sum_eq_zero fun j _ => ?_
    by_cases prim : j.val.Coprime D
    · obtain ⟨n,cop,eq⟩ := h.twist code prim unit
      have sum := h.transformed cop
      rw [← g.sum_comp] at sum
      simp only [response,zero_mul,add_zero,← eq,← sum_mul,← mul_sum,sum,mul_zero]
    simp only [response,vector,vanish C bal j prim,zero_mul,sum_const_zero]
  rw [combine_scores] at z
  exact_mod_cast (mul_eq_zero.mp z).resolve_left
    (show (D : ℂ) ≠ 0 by exact_mod_cast NeZero.ne D)

theorem Wave.nonneg (h : Wave k q A B W) (cg : Chart g) (code : Encodes g e W)
    (bal : Balanced C) (unit : b.val.Coprime D) (a : Fin 11) (ha : a ≠ 0) :
    0 ≤ 24 * kernel C 0 0 + 11 * score C e b a := by
  have point (j : Fin D) :
      0 ≤ 24 * (∑ x, vector C j x * star (vector C j x)).re +
        11 * (response C e j b a).re := by
    by_cases prim : j.val.Coprime D
    · obtain ⟨n,cop,eq⟩ := h.twist code prim unit
      have pos := h.positive cop (test g C j a)
      rw [test_square g C j a ha,test_form (W := fun t => W t ^ n) cg C a ha eq] at pos
      exact pos
    simp [response,vector,vanish C bal j prim]
  have total := sum_nonneg (s := univ) fun j _ => point j
  rw [sum_add_distrib,← mul_sum,← mul_sum,← Complex.re_sum,← Complex.re_sum,
    weight,combine_scores] at total
  have bound : 0 ≤ (D : ℝ) * (24 * (kernel C 0 0 : ℝ) + 11 * (score C e b a : ℝ)) := by
    simp only [Complex.mul_re,Complex.intCast_re,Complex.intCast_im,Complex.natCast_re,
      Complex.natCast_im,mul_zero,sub_zero] at total
    linarith
  exact_mod_cast nonneg_of_mul_nonneg_right bound
    (show 0 < (D : ℝ) by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D))

end ConductorDescent.Interval.Small.ElevenSites
