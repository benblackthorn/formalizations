module

public import RFT31TriCounts
public import RFT31RigidGuards

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace

open RigidTrace

variable {ξ ω : ℂ} {w : Word}

theorem flat_eval (v : Phase → ℤ) (hv : flatSix v) (hξ : IsPrimitiveRoot ξ 9) :
    (∑ d : Phase, (v d : ℂ) * ξ ^ d.val) =
    (v 0 : ℂ) + (v 3 : ℂ) * ξ ^ 3 + (v 6 : ℂ) * ξ ^ 6 := by
  obtain ⟨h4, h7, h5, h8⟩ := hv
  rw [on_colors, h4, h7, h5, h8]
  change (v 0 : ℂ) * ξ ^ 0 + (v 1 : ℂ) * ξ ^ 1 + (v 2 : ℂ) * ξ ^ 2 +
    (v 3 : ℂ) * ξ ^ 3 + (v 1 : ℂ) * ξ ^ 4 + (v 2 : ℂ) * ξ ^ 5 +
    (v 6 : ℂ) * ξ ^ 6 + (v 1 : ℂ) * ξ ^ 7 + (v 2 : ℂ) * ξ ^ 8 = _
  calc
    _ = (v 0 : ℂ) + (v 3 : ℂ) * ξ ^ 3 + (v 6 : ℂ) * ξ ^ 6 +
        ((v 1 : ℂ) * ξ + (v 2 : ℂ) * ξ ^ 2) * (1 + ξ ^ 3 + ξ ^ 6) := by ring
    _ = _ := by rw [third hξ, mul_zero, add_zero]

theorem dc_value (hp : plainTest w) (hξ : IsPrimitiveRoot ξ 9) (ω : ℂ) :
    amplitude w ξ ω 0 = -1 := by
  obtain ⟨hf, h0, h3, h6⟩ := hp
  simp only [amplitude, ZMod.val_zero, pow_zero, one_pow, mul_one]
  rw [plain, flat_eval _ hf hξ, h0, h3, h6]
  calc
    _ = 3 * (1 + ξ ^ 3 + ξ ^ 6) - 1 := by norm_num; ring
    _ = _ := by rw [third hξ]; ring

theorem ny_value (hp : signedTest w) (hξ : IsPrimitiveRoot ξ 9)
    (hω : IsPrimitiveRoot ω 26) :
    amplitude w ξ ω 13 = jump ξ ∨ amplitude w ξ ω 13 = -jump ξ := by
  have he : amplitude w ξ ω 13 = ∑ j : Time, (parity j : ℂ) * ξ ^ (w j).val := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [show (13 : Time).val = 13 from rfl, half_root hω, parity_cast, mul_comm]
  obtain ⟨hf, h0, h6, h3⟩ := hp
  rw [he, by_color, flat_eval _ hf hξ, h0, h6]
  rcases h3 with h | h
  · right
    rw [h]
    norm_num [jump]; ring
  · left
    rw [h]
    norm_num [jump]; ring

theorem fixed_values (hp : accepted w) (hξ : IsPrimitiveRoot ξ 9)
    (hω : IsPrimitiveRoot ω 26) :
    energy w ξ ω 0 = 1 ∧ energy w ξ ω 13 = 27 := by
  constructor
  · rw [energy, dc_value hp.1 hξ]
    simp
  · rw [energy]
    rcases ny_value hp.2.1 hξ hω with h | h
    · rw [h, jump_energy hξ]
    · rw [h, map_neg, neg_mul_neg, jump_energy hξ]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace
