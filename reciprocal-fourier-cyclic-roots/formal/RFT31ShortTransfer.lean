module

public import RFT31ShortStatement
import Mathlib.RingTheory.RootsOfUnity.Minpoly

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.ShortRelation

open Polynomial
open scoped Classical

variable {ι : Type} {s : Finset ι} {a : ι → ℤ} {z : ι → ℂ} {N M p e : ℕ}

/-- Only the entries on the selected finite set have to be Nth roots. -/
theorem transfer (hn : 0 < N) (hz : ∀ i ∈ s, z i ^ N = 1) (hw : weighted s a z = 0)
    {m : ℕ} (hm : m.Coprime N) :
    (∑ i ∈ s, (a i : ℂ) * z i ^ m) = 0 := by
  let : NeZero N := ⟨hn.ne'⟩
  let ξ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hξ : IsPrimitiveRoot ξ N := Complex.isPrimitiveRoot_exp N hn.ne'
  have hr : ∀ i, ∃ j : ℕ, i ∈ s → ξ ^ j = z i := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨j, _, hj⟩ := hξ.eq_pow_of_pow_eq_one (hz i hi)
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => False.elim (hi h)⟩
  choose r he using hr
  let P : Polynomial ℤ := ∑ i ∈ s, (a i : Polynomial ℤ) * X ^ r i
  have evalP (k : ℕ) : aeval (ξ ^ k) P = ∑ i ∈ s, (a i : ℂ) * z i ^ k := by
    unfold P
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [map_mul, map_intCast, map_pow, aeval_X, ← pow_mul, Nat.mul_comm k,
      pow_mul, he i hi]
  have hP : aeval ξ P = 0 := by
    have ha := evalP 1
    simp only [pow_one] at ha
    exact ha.trans hw
  have hd : minpoly ℤ ξ ∣ P :=
    minpoly.isIntegrallyClosed_dvd (hξ.isIntegral hn) hP
  obtain ⟨Q, hQ⟩ := hd
  rw [← evalP, hQ, map_mul, hξ.minpoly_eq_pow_coprime hm, minpoly.aeval, zero_mul]

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.ShortRelation
