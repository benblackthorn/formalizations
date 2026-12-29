module

public import RFT31ChannelsStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit

variable {ω u : ℂ} {w P : Time → ℂ} {T : Finset Time} {n : ℕ}
  {z i : R} {d b c : Bool}

theorem labelExpansion (hω : IsPrimitiveRoot ω 26) (P : Time → ℂ) (a : R) (b : Bool) :
    read (forward ω) P (slot b a) = ∑ i : R, ch ω a i * mode P b i := by
  have he := readTurn hω P a (slot b 1)
  simp only [turn,(T39Parity.unpack b 1).1,(T39Parity.unpack b 1).2,mul_one,one_mul] at he
  exact he

theorem wholeHalf (hω : IsPrimitiveRoot ω 26) (hs : rowSource ω P w) (b : Bool) :
    (∑ a : R, w (slot b a)) = 13 * mode P b 0 := by
  rw [← hs.2.1]
  simp only [labelExpansion hω]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,ch,CongruenceTorus.character_total (rootPrimitive hω)]
  rw [Finset.sum_eq_single 0]
  · rw [ite_eq_left rfl,Nat.cast_ofNat]
  · intro i _ hi
    rw [ite_eq_right hi,zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem switched (w : Time → ℂ) (b c : Bool) :
    (∑ k ∈ cut b c, w k) = (∑ a : R, w (slot b a)) + (w (anchor c) - w (anchor b)) := by
  let f (k : Time) := if k ∈ cut b c then w k else 0
  have he : (∑ k ∈ cut b c, w k) = ∑ k, f k := by
    unfold f
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hp (a : R) :
      f (base a) + f (alt a) = w (slot b a) +
        (if a = 0 then (w (anchor c) - w (anchor b)) else 0) := by
    change f (slot false a) + f (slot true a) = _
    unfold f
    simp only [cutMem, (T39Parity.unpack false a).1, (T39Parity.unpack true a).1,
      (T39Parity.unpack false a).2,(T39Parity.unpack true a).2]
    by_cases h : a = 0
    · subst a
      cases c <;> simp [slotZero]
    cases b <;> simp [h]
  rw [he,T39Parity.split]
  simp only [hp,Finset.sum_add_distrib]
  simp

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels
