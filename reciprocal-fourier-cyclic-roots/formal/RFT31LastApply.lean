module

public import RFT31LastProject

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

variable {ι : Type} {s : Finset ι} {x : ι → ℕ} {q : ℤ} {ξ : ℂ}

/-- No multiplicativity of d or primeness of the modulus is required. -/
theorem project {m : ℕ} {d : ℕ → ZMod m} (hd : admissible d)
    (hξ : IsPrimitiveRoot ξ conductor) (he : (∑ i ∈ s, ξ ^ x i) = (q : ℂ)) :
    (∑ i ∈ s, d (x i)) = (q : ZMod m) * d 0 := by
  obtain ⟨e, hp, hd⟩ := hd
  simp only [hd, ← reproduce_diff e hp]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  have hh := congrArg (Int.castRingHom (ZMod m)) (integer_relation hξ he (conductor-a))
  rw [map_sum, map_mul] at hh
  change (∑ i ∈ s, ((diff atom steps (x i+(conductor-a)) : ℤ) : ZMod m)) =
    (q : ZMod m) * ((diff atom steps (conductor-a) : ℤ) : ZMod m) at hh
  rw [← Finset.mul_sum, hh, zero_add]
  ring

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
