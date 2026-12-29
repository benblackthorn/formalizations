module

public import RFT31HalfTwist

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {u t v ω : ℂ} {m r p : ℕ} {S : Finset Label} {f : ℂ → ℂ}
variable {c : ZMod 5 → ℂ} {i : Fin 29} {b : Bool}

theorem fifth_primitive (ht : t^30 = 1) (he : t^6 ≠ 1) : IsPrimitiveRoot (t^6) 5 := by
  classical
  apply isPrimitiveRoot_of_mem_nthRootsFinset (by decide : Nat.Prime 5) _ he
  apply (Polynomial.mem_nthRootsFinset (by decide : 0 < 5) (1 : ℂ)).2
  rw [← pow_mul]
  exact ht

theorem thirty (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26) (ht : t^30 = 1)
    (hS : S.Nonempty) (hU : S ≠ Finset.univ)
    (hs : subtotal S (word i b) u ω t = 26*(r : ℂ)) : t^6 = 1 := by
  by_contra hn
  have hf : represents (fun y => lag (member i b u y) 13) (slots (word i b) u) :=
    fun _ hh => half_series hu hh _
  obtain ⟨hm, hb⟩ := table_entries i b hu
  have he : (t^25)^6 = 1 := by rw [← pow_mul]; exact enlarged ht (by decide)
  refine impossible (D := mark S) hf hm hb (fifth_primitive ht hn) he
    (deficit_ne hS hU r) ?_
  intro j hj
  have hy : (t^25 * (t^6)^j.val)^30 = 1 := by
    rw [mul_pow, pow_flip t 25 30, pow_flip _ j.val 30, pow_flip t 6 30, ht,
      one_pow, one_pow, one_pow, mul_one]
  exact small_trace (i := i) (b := b) hu hw hy (fifth_values hu hw ht hs j hj)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
