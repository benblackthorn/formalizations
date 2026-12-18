module

public import ConductorDescent.Interval.Small.Eleven.Alphabet

/-!
# Orthogonality over all frequency indices
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
open scoped Fin.CommRing

variable {D : ℕ} [NeZero D]


/-- Value of frequency j at the exponent class i modulo D. -/
@[expose]
noncomputable def tone (j i : Fin D) : ℂ := root D ^ (i*j).val

theorem tone_zero (j : Fin D) : tone j 0 = 1 := by simp [tone]

theorem tone_add (j i l : Fin D) : tone j (i+l) = tone j i * tone j l := by
  rw [tone,tone,tone,add_mul,Fin.val_add,
    ← pow_eq_pow_mod _ (root_primitive _ (NeZero.ne D)).pow_eq_one,pow_add]

theorem tone_star (j i : Fin D) : star (tone j i) = tone j (-i) := by
  rw [star_eq_inv (NeZero.ne D)
    (show IsLetter D (tone j i) from letter_pow (root_primitive _ (NeZero.ne D)).pow_eq_one)]
  exact (eq_inv_of_mul_eq_one_left (by rw [← tone_add,neg_add_cancel,tone_zero])).symm

theorem orthogonal (i : Fin D) :
    ∑ j, tone j i = if i = 0 then (D : ℂ) else 0 := by
  split
  next hi => simp [hi,tone_zero]
  next hi =>
    have ne : tone 1 i ≠ 1 := by
      rw [← tone_zero (D := D) 1,tone,tone,mul_one,mul_one]
      exact fun eq => hi (Fin.ext ((root_primitive D (NeZero.ne D)).pow_inj i.isLt
        (0 : Fin D).isLt eq))
    have eq : (∑ j, tone j i) * tone 1 i = ∑ j, tone j i := by
      rw [sum_mul]
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight 1) (fun j => tone j i))
      apply sum_congr rfl
      intro j _
      change tone j i * tone 1 i = tone (j + 1) i
      rw [tone,tone,tone,mul_add,Fin.val_add,
        ← pow_eq_pow_mod _ (root_primitive _ (NeZero.ne D)).pow_eq_one,pow_add]
    exact (mul_eq_zero.mp (by rw [mul_sub,eq,mul_one,sub_self] :
      (∑ j, tone j i) * (tone 1 i - 1) = 0)).resolve_right (sub_ne_zero.mpr ne)

theorem delta (i l d : Fin D) :
    ∑ j, tone j i * star (tone j l) * tone j d = if i+d = l then (D : ℂ) else 0 := by
  simp only [tone_star,← tone_add]
  rw [show i + -l + d = i+d-l by abel,orthogonal]
  simp only [sub_eq_zero]

end ConductorDescent.Interval.Small.ElevenSites
