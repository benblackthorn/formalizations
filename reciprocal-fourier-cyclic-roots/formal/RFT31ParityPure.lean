module

public import RFT31ParityModes

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Parity

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre Twin

variable {A B : Time → Time → ℂ} {x : Time → ℂ} {w : Time → ℂ}
  {d b c : Bool} {ω : ℂ} {q : Slots Time}

theorem signNe (b : Bool) : sign b ≠ 0 := by cases b <;> simp [sign,
    RF.T41.Fourteen.Newton.JZero.spin]

theorem zeroPair (hz : block x b = 0) (j : Time) :
    j ∈ zeros x ↔ j+13 ∈ zeros x := by
  have he : x j + sign b * x (j+13) = 0 := congrFun hz j
  rw [mem_zeros,mem_zeros]
  constructor
  · intro hj
    rw [hj,zero_add] at he
    exact (mul_eq_zero.mp he).resolve_left (signNe b)
  · intro hj
    rw [hj,mul_zero,add_zero] at he
    exact he

theorem pureEven (ha : chart A) (hd : dual A B)
    (hm : zeros (read A x) = cut b b) : Even (zeros x).card := by
  refine ⟨∑ i : R, if alt i ∈ zeros x then 1 else 0,?_⟩
  rw [splitCard,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [show base i ∈ zeros x ↔ alt i ∈ zeros x from
    zeroPair (vanishBlock ha hd hm) (base i)]

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Parity
