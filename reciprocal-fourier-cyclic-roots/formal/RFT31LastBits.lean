module

public import RFT31LastTarget
public import RFT31LastCardinality
public import RFT31LastEven

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open CongruenceTorus HalfGuard AnchorSlot

variable {ξ u t ω : ℂ} {a p m k : ℕ} {S : Finset Label} {q : ℤ} {i : Fin 29} {b : Bool}

theorem mark8_nonzero (f g : Label) (hs : S.card = 13) :
    (∑ k ∈ S, mark8 f g k) ≠ 0 := by
  have hx : (∑ k ∈ S, if k = f then (2 : ZMod 8) else 0) =
      (if f ∈ S then 2 else 0) := by simp
  have hy : (∑ k ∈ S, if k = g then (6 : ZMod 8) else 0) =
      (if g ∈ S then 6 else 0) := by simp
  unfold mark8
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hx, hy, Finset.sum_const, hs]
  split <;> split <;> decide

theorem even_zero (z : ℤ) : ((2*z : ℤ) : ZMod 8) * 4 = 0 := by
  rw [Int.cast_mul, Int.cast_ofNat, mul_comm 2, mul_assoc,
    show (2 : ZMod 8)*4 = 0 by decide, mul_zero]

theorem normalized_safe (hξ : IsPrimitiveRoot ξ conductor)
    (hp : selected (word i false) a) {r : ℕ} :
    ¬obstruction (individual i b (normU ξ) (normW ξ) (ξ^a)) S r := by
  intro h
  have hs := thirteen_bits hξ h
  obtain ⟨z,hz⟩ := even_target (normal_cube hξ) (normal_fourier hξ)
    (normal_nonzero hξ a) h
  obtain ⟨d,hd,h0,f,g,hk⟩ := hp
  apply mark8_nonzero f g hs
  have hh := project_labels hd hξ hz
  rw [h0, even_zero] at hh
  rw [← hh]
  exact Finset.sum_congr rfl (fun k _ => (hk k).symm)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
