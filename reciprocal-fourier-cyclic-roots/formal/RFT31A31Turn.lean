module

public import RFT31A31Ends
public import Mathlib.Data.Fintype.Card

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank

/-- Squared time root raised to the slot index. -/
@[expose] def eta31 (ω : ℂ) (b : Slot) : ℂ := (ω^2)^b.val

theorem primitive_eta {ω : ℂ} (hω : IsPrimitiveRoot ω 26)
    {b : Slot} (hb : b ≠ 0) : IsPrimitiveRoot (eta31 ω b) 13 := by
  have cop : ∀ i : Slot, i ≠ 0 → Nat.Coprime i.val 13 := by decide
  exact (fourier_square hω).pow_of_coprime b.val (cop b hb)

theorem raised_slot {ω : ℂ} (hω : IsPrimitiveRoot ω 26)
    (b i : Slot) : (ω^2)^(slotAt b i.val).val = (eta31 ω b)^i.val := by
  let n := b.val*i.val
  change (ω^2)^(n%13) = ((ω^2)^b.val)^i.val
  calc
    _ = (ω^2)^(n%13) * ((ω^2)^13)^(n/13) := by
      simp [(fourier_square hω).pow_eq_one]
    _ = (ω^2)^n := by rw [← pow_mul (ω^2) 13, ← pow_add, Nat.mod_add_div]
    _ = _ := pow_mul (ω^2) b.val i.val

/-- Multiplication by b, never b⁻¹. The two original frequencies are
2(bi) and 2(bi)+13 modulo 26, with their original parity. -/
@[expose] def turn31 {ω : ℂ} (hω : IsPrimitiveRoot ω 26) {b : Slot} (hb : b ≠ 0) :
    (Slot × Bool) ≃ Label :=
  let f : Slot → Slot := fun i => slotAt b i.val
  let hinj : Function.Injective f := by
    intro i j he
    have hpow : (eta31 ω b)^i.val = (eta31 ω b)^j.val := by
      rw [← raised_slot hω b i, ← raised_slot hω b j]
      exact congrArg (fun k : Slot => (ω^2)^k.val) he
    exact Fin.ext ((primitive_eta hω hb).pow_inj i.isLt j.isLt hpow)
  let a : Slot ≃ Slot := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  (Equiv.prodCongr a (Equiv.refl Bool)).trans frequency

theorem turn31_apply {ω : ℂ} (hω : IsPrimitiveRoot ω 26)
    {b : Slot} (hb : b ≠ 0) (i : Slot) (l : Bool) :
    turn31 hω hb (i,l) = frequency (slotAt b i.val,l) := rfl

theorem turn31_zero {ω : ℂ} (hω : IsPrimitiveRoot ω 26)
    {b : Slot} (hb : b ≠ 0) (l : Bool) :
    turn31 hω hb (0,l) = frequency (0,l) := by
  have h : slotAt b 0 = 0 := by
    apply Fin.ext
    change (b.val*0)%13 = 0
    simp
  rw [turn31_apply]
  exact congrArg (fun a => frequency (a,l)) h

theorem away_square {η : ℂ} (hη : IsPrimitiveRoot η 13)
    {i : Slot} (hi : i ≠ 0) (l : Bool) :
    ((node η i l)^2)^13 = 1 ∧ (node η i l)^2 ≠ 1 := by
  have en : (node η i l)^2 = η^(i.val*2) := by
    cases l <;> simp [node, pow_mul]
  rw [en]
  constructor
  · rw [← pow_mul, Nat.mul_comm _ 13, pow_mul, hη.pow_eq_one, one_pow]
  · intro he
    obtain ⟨a,ha⟩ := hη.dvd_of_pow_eq_one (i.val*2) he
    have hlt : i.val < 13 := i.isLt
    apply hi
    apply Fin.ext
    change i.val = 0
    omega

/-- Diagonal and signed mixed contributions for family 31. -/
@[expose] def active31 (v w : ℂ) : ℂ :=
  diagonal31 w + (v*mixed31 w - v⁻¹*star (mixed31 w))

theorem lag_eta {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (hz : z ≠ 0) {b : Slot} (hb : b ≠ 0)
    {i : Slot} (hi : i ≠ 0) (l : Bool) :
    lagAt p31A q ω z (turn31 hω hb (i,l)) =
    27 + skew31 q * active31 (q^3*z) (node (eta31 ω b) i l) := by
  have ht : node (ω^2) (slotAt b i.val) l = node (eta31 ω b) i l := by
    simp only [node, raised_slot hω]
  obtain ⟨hx,hn⟩ := away_square (primitive_eta hω hb) hi l
  obtain ⟨hl,hc⟩ := actual_products hq hx hn
  rw [turn31_apply, lag_A31 hq hω hz, ht, hl, hc]
  exact phase_product hq _ _

end RFT31.OriginalSix.Pilot
