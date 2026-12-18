module

public import ConductorDescent.Statements.NineteenCirculants
import ConductorDescent.Interval.NineteenSigns
import ConductorDescent.Support.Nineteen.GramContrasts
import ConductorDescent.Support.Nineteen.ProfileIdentities
import ConductorDescent.Support.Nineteen.UniformDigits
import ConductorDescent.Support.Nineteen.CirculantFacts
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# The change of sign at the second real embedding
-/

public section

namespace ConductorDescent.Statements

open Order19

namespace Order19

open Finset
open Interval.Nineteen (sign Histograms)

variable {w v : Word} {D : Profiles} {Y : Time → ℤ} {ω : ℂ}
  {t : Time}

private noncomputable def radical (z : ℂ) := z + z^4 - (z^2 + z^3)

private theorem conjugate_radical (hw : IsPrimitiveRoot ω 5) :
    radical (ω^2) = -radical ω := by
  simp only [radical,← pow_mul,show 2*4 = 8 from rfl,show 2*3 = 6 from rfl,
    pow_eq_pow_mod 8 hw.pow_eq_one, pow_eq_pow_mod 6 hw.pow_eq_one]
  norm_num
  ring

private theorem cyclotomic (hw : IsPrimitiveRoot ω 5) :
    1 + ω + ω^2 + ω^3 + ω^4 = 0 := by
  have e := hw.geom_sum_eq_zero (by decide)
  simpa only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one] using e

private theorem real_radical (hw : IsPrimitiveRoot ω 5) :
    radical ω = (Real.sqrt 5 : ℂ) ∨ radical ω = -(Real.sqrt 5 : ℂ) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  have add : (ω + ω^4) + (ω^2 + ω^3) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact (show _ = 1 + ω + ω^2 + ω^3 + ω^4 by ring).trans (cyclotomic hw)
  have prod : (ω + ω^4) * (ω^2 + ω^3) = -1 := by
    calc
      _ = ω^6 + ω^4 + (ω^7 + ω^3) := by ring
      _ = _ := by
        rw [pow_eq_pow_mod 6 hw.pow_eq_one, pow_eq_pow_mod 7 hw.pow_eq_one]
        simpa only [show 6 % 5 = 1 from rfl,show 7 % 5 = 2 from rfl,pow_one] using add
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num),Complex.ofReal_ofNat]
  calc
    _ = ((ω + ω^4) + (ω^2 + ω^3))^2 - 4 * ((ω + ω^4) * (ω^2 + ω^3)) := by
      unfold radical
      ring
    _ = _ := by rw [add,prod]; norm_num

private theorem Fits.pooled_value (h : Fits w v D) (ne : t ≠ 1) (hw : IsPrimitiveRoot ω 5) :
    pooled ω w v t = 7 * (1 + ((D t).map (fun d => ω ^ d.val)).sum) := by
  have val := h.weighted ne (fun d => ω ^ d.val)
  rw [Fin.sum_univ_eq_sum_range (fun i => ω ^ i) 5,hw.geom_sum_eq_zero (by decide)] at val
  simp only [nsmul_eq_mul,Fin.val_zero,pow_zero] at val
  rw [pooled,val]
  push_cast
  ring

private theorem Fits.embedding (h : Fits w v D) (hw : Content w) (hv : Content v)
    (hω : IsPrimitiveRoot ω 5) (t : Time) :
    pooled ω w v t = (if t = 1 then 40 else 0) + 7 * radical ω * sign w v t := by
  have hist := h.histograms hw hv
  by_cases ht : t = 1
  · subst t
    norm_num [pooled,N,sign,Interval.Nineteen.tally,digitCount,differenceWord,Fin.sum_univ_five,
      Time,CyclicTime]
  obtain ⟨a,b,c,d⟩ := hist.recorded ht
  have cast {j : Digit} {n : ℤ} (e : (Interval.Nineteen.tally w v t j : ℤ) = n) :
      (N w v t j : ℂ) = n := by
    rw [← e,Int.cast_natCast]
    rfl
  rw [pooled,Fin.sum_univ_five,ite_eq_right ht,(h t ht).2.2.1,
    cast a,cast b,cast c,cast d]
  norm_num
  calc
    _ = 8 * (1 + ω + ω^2 + ω^3 + ω^4) + 7 * radical ω * sign w v t := by
      unfold radical
      ring
    _ = _ := by rw [cyclotomic hω, mul_zero, zero_add]

private theorem sum_real (h : SignedCirculant Y) : ∑ t, correctedKernel Y t = 40 := by
  simp only [correctedKernel,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum,
    ← Int.cast_sum,h.2.1,Int.cast_zero,mul_zero,add_zero]

private theorem negative (h : SignedCirculant Y) : SignedCirculant (-Y) := by
  refine ⟨by simp [h.1],by simp [sum_neg_distrib,h.2.1],fun t => ⟨?_,?_⟩⟩
  · simp only [Pi.neg_apply, (h.2.2 t).1]
  rcases (h.2.2 t).2 with e | e | e <;> simp [e]

private theorem embed_pos (h : Fits w v D) (hw : Content w) (hv : Content v)
    (hω : IsPrimitiveRoot ω 5) (hp : radical ω = (Real.sqrt 5 : ℂ)) (t : Time) :
    pooled ω w v t = (correctedKernel (sign w v) t : ℂ) := by
  rw [h.embedding hw hv hω, hp]
  unfold correctedKernel
  split_ifs <;> push_cast <;> rfl

private theorem embed_neg (h : Fits w v D) (hw : Content w) (hv : Content v)
    (hω : IsPrimitiveRoot ω 5) (hn : radical ω = -(Real.sqrt 5 : ℂ)) (t : Time) :
    pooled ω w v t = (correctedKernel (-sign w v) t : ℂ) := by
  rw [h.embedding hw hv hω, hn]
  unfold correctedKernel
  simp only [Pi.neg_apply,Int.cast_neg,mul_neg,neg_mul]
  split_ifs <;> push_cast <;> rfl

end Order19

/-- The corrected matrices at ω and ω² are the two real embeddings. Both
have row sum 40 and are positive semidefinite. -/
theorem symmetric_circulants_at_nineteen :
  ∀ w v D, Content w → Content v → Fits w v D → (∀ t, t ≠ 1 → Symmetric (D t)) →
    ∀ ω : ℂ, IsPrimitiveRoot ω 5 → ∃ Y, SignedCirculant Y ∧
      (∀ t, t ≠ 1 → pooled ω w v t = 7 * (1 + ((D t).map (fun d => ω ^ d.val)).sum)) ∧
      (∀ t, pooled ω w v t = (correctedKernel Y t : ℂ) ∧
        pooled (ω ^ 2) w v t = (correctedKernel (-Y) t : ℂ)) ∧
      (∑ t, correctedKernel Y t) = 40 ∧ (∑ t, correctedKernel (-Y) t) = 40 ∧
      Positive (correctedKernel Y) ∧ Positive (correctedKernel (-Y)) := by
  intro w v D hw hv h _ ω hω
  have h₂ := hω.pow_of_coprime 2 (by decide)
  have hy := signed_circulant (h.histograms hw hv).signed
  have sy := sum_real hy
  have sn := sum_real (negative hy)
  obtain ⟨py,pn⟩ := h.positive_pair hw hv
  have val := fun t ht => h.pooled_value (t := t) ht hω
  rcases real_radical hω with hp | hn
  · have e : radical (ω^2) = -(Real.sqrt 5 : ℂ) := by rw [conjugate_radical hω,hp]
    exact ⟨_,hy,val,fun t => ⟨embed_pos h hw hv hω hp t,embed_neg h hw hv h₂ e t⟩,sy,sn,py,pn⟩
  have e : radical (ω^2) = (Real.sqrt 5 : ℂ) := by rw [conjugate_radical hω,hn,neg_neg]
  refine ⟨_,negative hy,val,?_,sn,?_,pn,?_⟩
  · rw [neg_neg]
    exact fun t => ⟨embed_neg h hw hv hω hn t,embed_pos h hw hv h₂ e t⟩
  · rwa [neg_neg]
  rwa [neg_neg]

theorem symmetric_circulants_at_nineteen_statement : SymmetricCirculantsAtNineteen :=
  symmetric_circulants_at_nineteen

end ConductorDescent.Statements
