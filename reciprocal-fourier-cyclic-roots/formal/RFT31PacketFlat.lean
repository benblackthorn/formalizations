module

public import RFT31PacketAccept
public import RFT31PacketValue
public import RFT31PeelCubic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29

variable {u t : ℂ} {w : ℕ × ℕ} {h : ℕ}

theorem place_value (u t : ℂ) (i a : ℕ) (ha : a < 3) :
    term u t (3*i+a) = t^i * u^a := by
  rw [term, show (3*i+a)/3 = i by omega, show (3*i+a)%3 = a by omega]

theorem triple (hu : IsPrimitiveRoot u 3) (t : ℂ) (hw : checks w h = true) (i : ℕ)
    (hi : i < 5) :
    (tally w h (3*i) : ℂ) * term u t (3*i) +
    (tally w h (3*i+1) : ℂ) * term u t (3*i+1) +
    (tally w h (3*i+2) : ℂ) * term u t (3*i+2) = 0 := by
  obtain ⟨h1, h2⟩ := blocks hw i hi
  have h0 : term u t (3*i) = t^i * u^0 := place_value u t i 0 (by decide)
  rw [← h1, ← h2, h0, place_value _ _ i 1 (by decide), place_value _ _ i 2 (by decide)]
  linear_combination ((tally w h (3*i) : ℂ) * t^i) * triangle hu

theorem flat_sum (hu : IsPrimitiveRoot u 3) (t : ℂ) (hw : checks w h = true) :
    readAt u t (tally w h) = 0 := by
  let F := fun j => (tally w h j : ℂ) * term u t j
  have e (i : ℕ) (hi : i ≤ 5) : (∑ j ∈ Finset.range (3*i), F j) = 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show 3*(i+1) = 3*i+1+1+1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega), zero_add]
      exact triple hu t hw i (by omega)
  exact e 5 (by decide)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29
