module

public import RFT31ParitySplit

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Parity

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre Twin

variable {A B : Time → Time → ℂ} {x : Time → ℂ} {w : Time → ℂ}
  {d b c : Bool} {ω : ℂ} {q : Slots Time}

theorem readFlip (ha : chart A) (x : Time → ℂ) (k : Time) :
    read A (flip x) k = sign (parity k) * read A x k := by
  let e := Equiv.addRight (13 : Time)
  rw [BoundaryFibre.read,← Equiv.sum_comp e (fun i => A k i * flip x i),
    BoundaryFibre.read, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change A k (i+13) * x (i+13+13) = sign (parity k) * (A k i * x i)
  rw [ha.1,altFlip,mul_assoc]

theorem readAdd (A : Time → Time → ℂ) (x y : Time → ℂ) (k : Time) :
    read A (x+y) k = read A x k + read A y k := by
  simp only [BoundaryFibre.read,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem readBlock (ha : chart A) (x : Time → ℂ) (k : Time) (b : Bool) :
    read A (block x b) k = if parity k = b then 2 * read A x k else 0 := by
  change read A (x + sign b • flip x) k = _
  rw [readAdd,read_scale,readFlip ha]
  cases parity k <;> cases b <;> simp [sign,RF.T41.Fourteen.Newton.JZero.spin] <;> ring

theorem vanishBlock (ha : chart A) (hd : dual A B)
    (hm : zeros (read A x) = cut b b) : block x b = 0 := by
  apply readsInjective hd
  funext k
  rw [readBlock ha]
  have hz : read A 0 k = 0 := by simp [BoundaryFibre.read]
  rw [hz]
  by_cases h : parity k = b
  · have he := (mem_zeros (read A x) k).mp (hm.symm ▸ (cutSlot k b).mpr h)
    rw [ite_eq_left h,he,mul_zero]
  · rw [ite_eq_right h]

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Parity
