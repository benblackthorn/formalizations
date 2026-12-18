module

public import ConductorDescent.Interval.Small.Eleven.Coding
import ConductorDescent.SmallNorm.PentadBounds

/-!
# Recovering the wave on primitive frequencies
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


/-- Evaluate the exponent scaled by b at frequency j, returning zero for a missing entry. -/
@[expose]
noncomputable def digit (j b : Fin D) : Option (Fin D) → ℂ
  | none => 0
  | some d => tone j (d*b)

theorem Wave.twist (h : Wave k q A B W) (code : Encodes g e W)
    (prim : j.val.Coprime D) (unit : b.val.Coprime D) :
    ∃ n, n.Coprime k ∧ ∀ x, W (g x) ^ n = digit j b (e x) := by
  obtain ⟨n,cop,congr⟩ := Time.Ten.lift_unit h.odd.pos (Nat.pos_of_ne_zero (NeZero.ne D))
    (unit.mul_left prim)
  refine ⟨n,cop,fun x => ?_⟩
  rw [code]
  cases e x with
  | none => exact zero_pow (h.npos cop).ne'
  | some d =>
    have pow := (root_primitive D (NeZero.ne D)).pow_eq_one
    rw [digit,tone,read,pow_right_comm,pow_eq_pow_of_modEq congr pow,
      ← pow_mul,Nat.mul_comm _ d.val,mul_assoc,Fin.val_mul,Fin.val_mul,
      ← pow_eq_pow_mod _ pow,pow_mul]
    rw [pow_mul (root D) d.val,← pow_eq_pow_mod _ (show (root D ^ d.val) ^ D = 1 by
      rw [pow_right_comm,pow,one_pow])]

/-- Integer correlation of the grid at time shift s and exponent shift d. -/
@[expose]
noncomputable def kernel (C : Grid D) (s : Fin 11) (d : Fin D) : ℤ :=
  ∑ x, innerSum (C x) (C (x+s)) d

/-- Sample the correlation at s and the scaled exponent, contributing zero for none. -/
@[expose]
noncomputable def sample (C : Grid D) (s : Fin 11) (b : Fin D) : Option (Fin D) → ℤ
  | none => 0
  | some d => kernel C s (d*b)

/-- Complex test vector obtained by projecting every grid row at frequency j. -/
@[expose]
noncomputable def vector (C : Grid D) (j : Fin D) (x : Fin 11) := projection (C x) j

theorem weighted (C : Grid D) (s : Fin 11) (b : Fin D) (o : Option (Fin D)) :
    ∑ j, ∑ x, vector C j x * star (vector C j (x+s)) * digit j b o =
      (D : ℂ) * (sample C s b o : ℂ) := by
  cases o with
  | none => simp [digit,sample]
  | some d =>
    rw [sum_comm,sample,kernel,Int.cast_sum,mul_sum]
    exact sum_congr rfl fun x _ => paired (C x) (C (x+s)) (d*b)

theorem weight (C : Grid D) :
    ∑ j, ∑ x, vector C j x * star (vector C j x) = (D : ℂ) * kernel C 0 0 := by
  simpa only [digit,sample,zero_mul,tone_zero,mul_one,add_zero] using
    weighted C 0 0 (some 0)

end ConductorDescent.Interval.Small.ElevenSites
