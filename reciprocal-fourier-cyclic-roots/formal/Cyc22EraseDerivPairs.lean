module

public import Cyc22EraseDerivPoint

public section

/- Two polynomial identities. Neither is an assertion about
   closed-point values alone. The fixed-reference pairing never
   divides by a coordinate on A or B. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

variable (c : Choice q k h w)

theorem exchange (b : G → Poly) :
    (∑ j, fwd q b j * Uv j) = ∑ i, b i * dual q Uv i := by
  simp only [fwd,dual,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem pair_at (b : G → Poly) :
    (∑ i, b i*Dv i) + (∑ j, fwd q b j*Uv j) =
    ∑ i, b i*equation c (.annihilate i) := by
  rw [exchange,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change b i*Dv i + b i*dual q Uv i = b i*(Dv i+dual q Uv i)
  rw [mul_add]

theorem weights : (∑ i, α c i) + (∑ j, β c j) = 0 := by
  let z := ∑ _i : G, (1 : Poly)
  have l : (∑ i, α c i) = z + vs*scalar (∑ i, c.μ i) := by
    simp only [α,z,scalar,Finset.sum_add_distrib,map_sum,Finset.mul_sum]
  have r : (∑ j, β c j) = -z + vs*scalar (∑ j, c.ν j) := by
    simp only [β,z,scalar,Finset.sum_add_distrib,map_sum,Finset.mul_sum,
      Finset.sum_neg_distrib]
  rw [l,r]
  calc
    _ = vs*(scalar (∑ i, c.μ i)+scalar (∑ j, c.ν j)) := by ring
    _ = 0 := by
      simp only [scalar]
      rw [← map_add,c.balanced,map_zero,mul_zero]

theorem total_rows :
    (∑ i, equation c (.time i)) + (∑ j, equation c (.freq j)) =
      ∑ i, Xv i*equation c (.annihilate i) := by
  change (∑ i, (Xv i*Dv i - vr*α c i)) + (∑ j, (fwd q Xv j*Uv j - vr*β c j)) = _
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,← pair_at]
  calc
    _ = ((∑ i, Xv i*Dv i) + ∑ j, fwd q Xv j*Uv j) -
         vr*((∑ i, α c i)+∑ j, β c j) := by ring
    _ = _ := by rw [weights,mul_zero,sub_zero]

theorem weighted_time (m : Marks q k h w) :
    (∑ i, lp q k w i*equation c (.time i)) =
      den q k*(∑ i, scalar (wave q w i)*Dv i) - vr*(∑ i, lp q k w i*α c i) := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change lp q k w i*(Xv i*Dv i-vr*α c i) = _
  calc
    _ = lp q k w i*Xv i*Dv i - vr*(lp q k w i*α c i) := by ring
    _ = _ := by rw [lp_mul m]; ring

theorem weighted_freq (m : Marks q k h w) :
    (∑ j, rp q k w j*equation c (.freq j)) =
      den q k*(∑ j, scalar (wave q (wave q w) j)*Uv j) - vr*(∑ j, rp q k w j*β c j) := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change rp q k w j*(Yv q j*Uv j-vr*β c j) = _
  calc
    _ = rp q k w j*Yv q j*Uv j - vr*(rp q k w j*β c j) := by ring
    _ = _ := by rw [rp_mul m]; ring

theorem fixed_rows (m : Marks q k h w) :
    (∑ i, lp q k w i*equation c (.time i)) + (∑ j, rp q k w j*equation c (.freq j)) +
      vr*clearedRow c =
      den q k * (∑ i, scalar (wave q w i)*equation c (.annihilate i)) := by
  have e := pair_at c (liftValues Poly (wave q w))
  rw [reference_read] at e
  change (∑ i, scalar (wave q w i)*Dv i) +
    (∑ j, scalar (wave q (wave q w) j)*Uv j) =
      ∑ i, scalar (wave q w i)*equation c (.annihilate i) at e
  rw [weighted_time c m,weighted_freq c m,clearedRow,← e]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
end
