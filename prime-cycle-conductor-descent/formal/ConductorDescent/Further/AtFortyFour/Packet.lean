module

public import ConductorDescent.Further.AtFortyFour.Higher

/-!
# The lag packets

When the lower alphabet does not contribute, a single exponent
residue in the high row already sums to zero in the original phases.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

variable {p n m : ℕ} {G : Type*} [Fintype G] [Group G]

theorem residue_sum (hp : p.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (p ^ (n+2))) (hm : m ∣ p ^ (n+1)) (b : ZMod m)
    {ι : Type*} [Fintype ι] (e : ι → ℕ) (hz : ∑ i, ζ ^ e i = 0) :
    ∑ i, (if (e i : ZMod m) = b then ζ ^ e i else 0) = 0 := by
  refine transfer_prime_power hp hζ
    (fun a => if (a : ZMod m) = b then ζ ^ a else 0) ?_ ?_ e hz
  · intro a
    have hd : m ∣ p ^ (n+2) := hm.trans (pow_dvd_pow _ (by omega))
    have ha : ((a % p ^ (n+2) : ℕ) : ZMod m) = a :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_mod_of_dvd a hd)
    rw [ha, ← pow_eq_pow_mod a hζ.pow_eq_one]
  intro r _
  have hω : IsPrimitiveRoot (ζ ^ (p ^ (n+1))) p :=
    hζ.pow (pow_pos hp.pos _) (pow_succ _ _)
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr hm
  simp only [Nat.cast_add, Nat.cast_mul, zero, zero_mul, add_zero, pow_add ζ, pow_mul ζ]
  by_cases hr : (r : ZMod m) = b
  · simp only [hr, ↓reduceIte, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun j => (ζ ^ (p ^ (n+1))) ^ j),
      hω.geom_sum_eq_zero hp.one_lt, mul_zero]
  simp [hr]

theorem packet (H : Higher p n G) (hm : m ∣ p ^ (n+1)) (b : ZMod m)
    (active : ∀ a : ℕ, p ∣ a → (a : ZMod m) ≠ b) (t : G) :
    ∑ x, (if ((H.high x).val : ZMod m) - (H.high (x*t)).val = b then
      powerRow H.root H.high x * star (powerRow H.root H.high (x*t)) else 0) = 0 := by
  let q := p ^ (n+2)
  have dead := active 0 (dvd_zero p)
  rw [Nat.cast_zero] at dead
  by_cases ht : t = 1
  · simp [ht, dead]
  have h := transfer_lag H.primitive H.low H.high (fun _ => rfl) (fun _ => rfl)
    (H.pair.1.2.2 t ht) (fun a => if (a : ZMod m) = b then H.root ^ a else 0)
    (residue_sum H.prime H.primitive hm b)
  have unused (x) : (((H.low x).val + q - (H.low (x*t)).val : ℕ) : ZMod m) ≠ b :=
    active _ (Nat.dvd_sub (dvd_add (H.lower x) (dvd_pow_self _ (by omega))) (H.lower _))
  have diff (x) : (((H.high x).val + q - (H.high (x*t)).val : ℕ) : ZMod m) =
      ((H.high x).val : ZMod m) - (H.high (x*t)).val := by
    have hd : m ∣ q := hm.trans (pow_dvd_pow _ (by omega))
    have le := (H.high (x*t)).isLt
    rw [Nat.cast_sub (by dsimp [q]; omega), Nat.cast_add,
      (ZMod.natCast_eq_zero_iff _ _).mpr hd, add_zero]
  dsimp only [q] at unused diff
  simp only [Nat.cast_zero, ite_eq_right dead, zero_add, ite_eq_right (unused _),
    sum_const_zero, diff, power_difference H.primitive] at h
  exact h

end ConductorDescent.FortyFour
