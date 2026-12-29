module

public import Cyc22TwelveGauss
public import Cyc22TwelveCyclotomic
public import Cyc22TwelveFoldDigits
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace SingleSeven

theorem tau_independent (q : C22ProjectiveRoot) {A B : ℚ}
    (h : algebraMap ℚ ℂ A + tau q * algebraMap ℚ ℂ B = 0) : A = 0 ∧ B = 0 := by
  have hpos : (∑ v, chi v * phase q v) = -tau q := by
    simpa [dual,chi_minus,chi_one] using chi_dual q (-1)
  let r : K → ℚ := fun v => (if v = 0 then A else 0) - B * (Fold.digit v : ℚ)
  have h0 : (∑ v, algebraMap ℚ ℂ (r v) * phase q v) = 0 := by
    calc
      _ = algebraMap ℚ ℂ A - algebraMap ℚ ℂ B * ∑ v, chi v * phase q v := by
        simp only [r,map_sub,map_mul,Fold.digit_complex,sub_mul,Finset.sum_sub_distrib,
          mul_assoc]
        simp [apply_ite,ite_mul,phase_zero,Finset.mul_sum]
      _ = algebraMap ℚ ℂ A + tau q * algebraMap ℚ ℂ B := by rw [hpos]; ring
      _ = 0 := h
  have hc := Fold.constant q h0
  have hp : r 1 = -B := by simp [r,Fold.digit]
  have hn : r (-1) = B := by
    simp [r,Fold.digit,show (-1:K)^5 = -1 by ring,show (-1:K) ≠ 1 by decide]
  have he : -B = B := hp.symm.trans ((hc 1).trans ((hc (-1)).symm.trans hn))
  have hb : B = 0 := by
    have hh : (2:ℚ)*B = 0 := by
      rw [two_mul]
      exact (congrArg (· + B) he.symm).trans (neg_add_cancel _)
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have ha := (hc 0).trans ((hc 1).symm.trans hp)
  exact ⟨by simpa [r,hb] using ha,hb⟩

theorem lift_factor {s : ℂ} (h : s = 1 ∨ s = -1) :
    ∃ b : ℚ, b ≠ 0 ∧ algebraMap ℚ ℂ b = s := by
  rcases h with rfl | rfl
  · exact ⟨1,one_ne_zero,map_one _⟩
  · exact ⟨-1,neg_ne_zero.mpr one_ne_zero,by simp⟩

theorem separate_tau (q : C22ProjectiveRoot) {s d : ℂ}
    (hs : s = 1 ∨ s = -1) (hd : d = 1 ∨ d = -1) {A B : ℚ}
    (h : d * algebraMap ℚ ℂ A + (s*tau q) * algebraMap ℚ ℂ B = 0) :
    A = 0 ∧ B = 0 := by
  obtain ⟨v,hv,ev⟩ := lift_factor hs
  obtain ⟨u,hu,eu⟩ := lift_factor hd
  have hh := tau_independent q (A:=u*A) (B:=v*B) (by
    rw [map_mul,map_mul,eu,ev, mul_left_comm (tau q) s,← mul_assoc s]
    exact h)
  exact ⟨(mul_eq_zero.mp hh.1).resolve_left hu,(mul_eq_zero.mp hh.2).resolve_left hv⟩

end SingleSeven

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
