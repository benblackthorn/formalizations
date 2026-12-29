module

public import RFT31T39WordTables
public import RFT31CyclicStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Reader

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Channels T39Word

variable {ω u ξ : ℂ} {d : Bool} {x y : Pair} {g : Move}

theorem lagTotals : ∀ (d : Bool) (i : R),
    evenLag d i + evenLag (!d) i = (if i = 0 then 52 else -2) ∧
      oddReal d i + oddReal (!d) i = -2 ∧ oddImag d i + oddImag (!d) i = 0 := by
  decide

theorem joined (hu : IsPrimitiveRoot u 3) (d : Bool) (h : Time) (hn : h ≠ 0) :
    period (source d u) h + period (source (!d) u) h = -2 := by
  have hp := measured hu d
  have hq := measured hu (!d)
  obtain ⟨he,hr,hi⟩ := lagTotals d (res h)
  have hslot := T39Parity.pack h
  cases hh : parity h
  · rw [hh] at hslot
    change base (res h) = h at hslot
    have hz : res h ≠ 0 := by
      intro hz
      rw [hz,baseZero] at hslot
      exact hn hslot.symm
    rw [ite_eq_right hz] at he
    rw [← hslot,hp.1,hq.1,← Int.cast_add,he]
    norm_num
  · rw [hh] at hslot
    change alt (res h) = h at hslot
    rw [← hslot,hp.2,hq.2]
    have ha : (oddReal d (res h) : ℂ) + (oddReal (!d) (res h) : ℂ) = -2 := by
      exact_mod_cast hr
    have hb : (oddImag d (res h) : ℂ) + (oddImag (!d) (res h) : ℂ) = 0 := by
      exact_mod_cast hi
    linear_combination ha + u * hb

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Reader
