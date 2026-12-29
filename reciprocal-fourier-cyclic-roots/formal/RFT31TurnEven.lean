module

public import RFT31TurnMod

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}

variable {p g d : ℕ} [NeZero p] {R : Type*} [CommRing R] [IsDomain R] [CharP R 2]

/-- Each colour has the same count parity in every residue class. -/
@[expose] def sameParity (D : Model K ω B) (p : ℕ) : Prop :=
  ∀ s : ZMod p, ∀ c ∈ colors D, tally D s c % 2 = tally D (0 : ZMod p) c % 2

theorem equal_parity (D : Model K ω B) (hω : IsPrimitiveRoot ω n)
    (hb : fixedOrder B 3) (f : ↥(integers K) →+* R)
    (hp : p.Prime) (hn : n = g*p) (hgp : ¬p ∣ g) (h2p : ¬2 ∣ p)
    (he : p ∣ 2^d+1) (hc : 3 ∣ 2^d+1)
    (hcard : ∀ s : ZMod p, (lane n s).card = g)
    (hs : ∀ k : ZMod n, residue p k ≠ 0 → f (readW D k) = 0) : sameParity D p := by
  have hu := collapsed D hω hb f hp Nat.prime_two hn hgp he hc hs
  have hm : (p : R) ≠ 0 := mt (CharP.cast_eq_zero_iff R 2 p).mp h2p
  intro s c h
  exact residue_counts D hb f Nat.prime_two (by decide) hc s 0 c (on_palette D hb h)
    ((hcard s).trans (hcard 0).symm) (mul_left_cancel₀ hm ((hu s).trans (hu 0).symm))

omit [NeZero p] in
theorem lift_columns (D : Model K ω B) (hp : sameParity D p)
    (F : ↥(integers K) → ↥(integers K)) :
    ∃ r : integers K, ∃ v : ZMod p → integers K, ∀ s : ZMod p,
      column (fun j => F (D.vals j)) s = r + 2 * v s := by
  classical
  let a (c : integers K) := tally D (0 : ZMod p) c % 2
  let b (s : ZMod p) (c : integers K) := tally D s c / 2
  refine ⟨∑ c ∈ colors D, (a c : integers K)*F c,
    fun s => ∑ c ∈ colors D, (b s c : integers K)*F c,?_⟩
  intro s
  have h (i : ZMod n) (_ : i ∈ lane n s) : D.vals i ∈ colors D :=
    Finset.mem_image_of_mem D.vals (Finset.mem_univ i)
  have hsum : column (fun j => F (D.vals j)) s =
      ∑ c ∈ colors D, (tally D s c : integers K) * F c := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_fiberwise_of_maps_to' h F).symm
  rw [hsum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c hc
  have he : tally D s c = a c + 2*b s c := by
    unfold a b
    rw [← hp s c hc,Nat.mod_add_div]
  rw [he,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,mul_assoc]

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
