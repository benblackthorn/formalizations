module

public import RFT31LastPrimary

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open CongruenceTorus HalfGuard AnchorSlot

variable {ξ u t ω : ℂ} {a p m k : ℕ} {S : Finset Label} {q : ℤ} {i : Fin 29} {b : Bool}

theorem normalize (hu : IsPrimitiveRoot u 3) (ht : IsPrimitiveRoot t m)
    (hd : 13 ∣ m) (h : m ∣ 156 ∨ m ∣ 390) :
    ∃ (ξ : ℂ) (j : Fin 3) (z : Fin 5), IsPrimitiveRoot ξ conductor ∧
      normU ξ = u ∧ ξ ^ parameter j z = t := by
  have hm : m ∣ conductor :=
    h.elim (fun a => dvd_trans a (by decide)) (fun a => dvd_trans a (by decide))
  have hN := (ht.pow_eq_one_iff_dvd _).mpr hm
  have part {d a : ℕ} (ha : conductor ∣ d*a) : (t^d)^a = 1 := by
    rw [← pow_mul]
    exact (ht.pow_eq_one_iff_dvd _).mpr (dvd_trans hm ha)
  have hx : IsPrimitiveRoot (t^300) 13 := by
    refine prime_root (by decide) (part (by decide)) ?_
    intro he
    exact (by decide : ¬13 ∣ 300) (dvd_trans hd (ht.dvd_of_pow_eq_one _ he))
  obtain ⟨j,hj,he⟩ := hu.eq_pow_of_pow_eq_one (part (d := 520) (by decide))
  have hc : (t^585)^2 = 1 ∨ t^156 = 1 := by
    rcases h with h | h
    · exact Or.inr ((ht.pow_eq_one_iff_dvd _).mpr h)
    · left
      rw [← pow_mul]
      exact (ht.pow_eq_one_iff_dvd _).mpr (dvd_trans h (by decide))
  obtain ⟨v,w,z,hv,hw,hy,hz⟩ := primary_slots (part (d := 585) (by decide))
    (part (d := 156) (by decide)) hc
  obtain ⟨ξ, hξ, h1, h2, h3, h4⟩ := combine_four hx hu hv hw
  refine ⟨ξ,⟨j,hj⟩,z,hξ,h2,?_⟩
  change ξ^(300 + 520*j + 585*slot z + 156*component z) = t
  rw [pow_add, pow_add, pow_add, pow_mul ξ 520, pow_mul ξ 585, pow_mul ξ 156,
    h1, h2, h3, h4, he, hy, hz, ← pow_add, ← pow_add, ← pow_add,
    ← periodic hN, show (300+520+585+156) % conductor = 1 by decide, pow_one]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
