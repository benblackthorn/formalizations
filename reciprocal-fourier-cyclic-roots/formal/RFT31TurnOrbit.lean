module

public import RFT31TurnRead
public import RFT31TurnField

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}

theorem silent_map {q : ℕ} {x : integers K} (hx : silent q x)
    (f : ↥(integers K) →+* ↥(integers K)) : silent q (f x) := by
  intro P hp hP
  exact hx (Ideal.comap f P) (hp.comap f)
    (by change f (q : integers K) ∈ P; rw [map_natCast]; exact hP)

theorem turn (D : Model K ω B) (hm : motions K (3*n))
    (hω : IsPrimitiveRoot ω n) (hb : fixedOrder B 3) (a : ℕ)
    (ha : a.Coprime (3*n)) (hc : a % 3 = 1) :
    ∃ f : ↥(integers K) →+* ↥(integers K), ∀ k : ZMod n,
      f (readW D k) = readW D ((a : ZMod n) * k) := by
  obtain ⟨f,hf⟩ := hm.2 a ha
  have hz : f D.z = D.z ^ a := hf D.z
    (by rw [Nat.mul_comm,pow_mul,D.frequency hω,one_pow])
  have he (j : ZMod n) : f (D.vals j) = D.vals j := by
    rw [hf (D.vals j) (by rw [pow_mul,D.cubic hb,one_pow]), ← periodic (D.cubic hb j) a,
      hc,pow_one]
  refine ⟨f, fun k => ?_⟩
  rw [readW,weight_map,hz,show (fun j => f (D.vals j)) = D.vals from funext he]
  have ht : D.z ^ ((a : ZMod n)*k).val = (D.z^a)^k.val := by
    rw [ZMod.val_mul,ZMod.val_natCast,periodic (D.frequency hω),pow_mul,
      periodic (D.frequency hω)]
  simp only [readW,weight,ht]

theorem turn_silent (D : Model K ω B) (hm : motions K (3*n))
    (hω : IsPrimitiveRoot ω n) (hb : fixedOrder B 3) {k : ZMod n} {q : ℕ}
    (hs : silent q (readW D k)) (a : ℕ) (ha : a.Coprime (3*n)) (hc : a % 3 = 1) :
    silent q (readW D ((a : ZMod n)*k)) := by
  obtain ⟨f,hf⟩ := turn D hm hω hb a ha hc
  rw [← hf]
  exact silent_map hs f

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
