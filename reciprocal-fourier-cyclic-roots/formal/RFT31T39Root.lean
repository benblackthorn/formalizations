module

public import RFT31T39Transport
public import RFT31T39Input
public import RFT31TernReadback

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.T39Graph

open CyclicFibre NinthFibre RigidTrace
open CongruenceTorus (profile connected torsion)
open CongruenceTorus.Indexed (mateFibre fixedOrder controlled opposite)

variable {ξ ω : ℂ} {x y : Pair}

open Ternary26

theorem t39_index : key 9 = ternary 9 :=
  reader_index (9 : Fin 32)

theorem third_order (b : Bool) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    fixedOrder (colorRow 9 b ζ) 3 := by
  have hp (j : Time) : (ζ ^ (orderThree 9 b j).val) ^ 3 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  exact ⟨by decide, fun j => by rw [colorRow, div_pow, hp, hp, div_one]⟩

theorem key_at : ninthAt (key 9) := on_ninth paired_key anchors_key

/-- Both actual T39 rows, at every third root of exact order three. -/
theorem third_at (b : Bool) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (hω : IsPrimitiveRoot ω 26) :
    atRow (colors ζ ω) ω (colorRow 9 b ζ) (colorRow 9 (!b) ζ) 3 := by
  obtain ⟨ξ, hξ, he⟩ := ninth_above_third hζ
  have ha := key_at.2.2 b ξ ω hξ hω
  rw [t39_index, native_row _ b hξ, native_row _ (!b) hξ, he] at ha
  have hc := roots_mem ζ ω
  have hu : ∀ j, colorRow 9 b ζ j ∈ colors ζ ω := fun _ =>
    (colors ζ ω).div_mem ((colors ζ ω).pow_mem hc.1 _) ((colors ζ ω).pow_mem hc.1 _)
  exact attach hω hc.2 hu ha.1 (third_order b hζ) ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1

theorem exceptional_pair : exceptional :=
  ⟨t39_index, key_at, fun _ h => class_at paired_key anchors_key h,
    fun b _ _ hζ hω => third_at b hζ hω⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.T39Graph
