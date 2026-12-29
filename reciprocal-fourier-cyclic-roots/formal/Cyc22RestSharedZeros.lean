module

public import Cyc22RestSheets

/-! The two common equations force simultaneous zeros, not just one equation. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet
open Polynomial

attribute [local instance] primeFact

variable {a b : F} {f g : Digits}

theorem Sheets.shared_zero (h : Sheets a b f g) {j : ℕ} (hj : j ≤ 4)
    {z : F} (hz : z = a ∨ z = b) :
    view (g j) (3+j) z = 0 ∧ view (f j) (6+j) z = 0 := by
  have hp : z ∈ bright a b := by rcases hz with rfl | rfl <;> simp [bright]
  have hn : z ∈ shadow a b := by rcases hz with rfl | rfl <;> simp [shadow]
  have hh : (10:F)*view (g j) (3+j) z = 0 := by
    calc
      _ = 5*view (g j) (3+j) z - (-5)*view (g j) (3+j) z := by ring
      _ = 0 := by rw [← h.plus j hj z hp, ← h.minus j hj z hn,sub_self]
  have he := (mul_eq_zero.mp hh).resolve_left (by decide : (10:F) ≠ 0)
  exact ⟨he, by rw [h.plus j hj z hp, he, mul_zero]⟩

theorem Sheets.cross (h : Sheets a b f g) {j : ℕ} (hj : j ≤ 4)
    (z : F) (hz : z ∈ stars a b) :
    view (f j) (6+j) z - hill z * view (g j) (3+j) z = 0 := by
  by_cases hs : z = a ∨ z = b
  · obtain ⟨hg,hf⟩ := h.shared_zero hj hs
    rw [hg,hf,mul_zero,sub_zero]
  obtain ⟨ha,hb⟩ := not_or.mp hs
  rcases Finset.mem_union.mp hz with hp | hn
  · have he : hill z = 5 := hill_root.mpr (by simpa [bright,ha,hb] using hp)
    rw [he,h.plus j hj z hp,sub_self]
  · have ho : hill (-z) = 5 := hill_root.mpr
      ((anti_iff _).mp (by simpa [shadow,ha,hb] using hn))
    have he : hill z = -5 := by rw [← ho,hill_minus,neg_neg]
    rw [he,h.minus j hj z hn,sub_self]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
