module

public import RFT31FifthScalar
import Mathlib.Algebra.GroupWithZero.Units.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {P : Further.Raw} {D : Lists} {u t : ℂ}

theorem nonzero (h : shape P) (b : Bool) (ht : ‖t‖ = 1) :
    Further.signed P b t 0 ≠ 0 := by
  have hc : P.color b 0 ≠ 0 := by
    intro he
    have h0 := h.1 b 0
    simp [he] at h0
  have hn : t ≠ 0 := by intro h0; simp [h0] at ht
  exact mul_ne_zero hc (zpow_ne_zero _ hn)

theorem shortSigned (h : shape P) : short (Further.source P) := by
  constructor
  · intro t ht b
    exact div_self (nonzero h b ht)
  intro b i j
  have hi := h.2 b i
  have hj := h.2 b j
  refine ⟨P.color b i / P.color b j, P.height b i - P.height b j, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, h.1 b i, h.1 b j, div_one]
  · omega
  · omega
  intro t ht
  have hn : t ≠ 0 := by intro h0; simp [h0] at ht
  change (Further.signed P b t i / Further.signed P b t 0) /
    (Further.signed P b t j / Further.signed P b t 0) = _
  rw [div_div_div_cancel_right₀ (nonzero h b ht), zpow_sub₀ hn]
  exact (div_mul_div_comm _ _ _ _).symm

/-- Colour and height data from one of the 29 starting pairs. -/
noncomputable abbrev raw29 (i : Fin 29) (u : ℂ) : Further.Raw :=
  ⟨fun b => Finite29.start (Finite29.AnchorSlot.word i b) u,
    fun b => Finite29.height (Finite29.AnchorSlot.word i b),fun _ => -1⟩

theorem shortStart (hu : IsPrimitiveRoot u 3) (i : Fin 29) : short (started i u) := by
  change short (Further.source (raw29 i u))
  apply shortSigned
  constructor
  · intro b j
    let k := Finite29.tone (Finite29.AnchorSlot.word i b) j.val
    change (u ^ k) ^ 6 = 1
    have he : u ^ 6 = 1 := twice hu.pow_eq_one
    rw [← pow_mul, Nat.mul_comm, pow_mul, he, one_pow]
  · intro b j
    let p := Finite29.AnchorSlot.word i b
    change -1 ≤ Finite29.height p j ∧ Finite29.height p j ≤ -1 + ((2 : ℕ) : ℤ)
    unfold Finite29.height Finite29.liftHeight
    have hm := Nat.mod_lt (p / 9 ^ j.val) (by decide : 0 < 9)
    omega

theorem shortSource (h : sampleGate D) (i : Origin) : short (supplied D i) := by
  cases i with
  | inl j => exact shortStart h.1 j
  | inr j => exact shortSigned ⟨(h.2 j).1,(h.2 j).2.1⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth
