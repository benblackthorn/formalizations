module

public import RFT31NineCompose

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

theorem unit_inverse {n : ℕ} {x : ZMod n} (h : IsUnit x) : IsUnit x⁻¹ := by
  obtain ⟨u, rfl⟩ := h
  rw [ZMod.inv_coe_unit]
  exact (u⁻¹).isUnit

/-- Move with inverse multipliers and compensating shifts and reversals. -/
abbrev reverseMove (g : Move) : Move where
  time := g.time⁻¹
  phase := g.phase⁻¹
  swap := g.swap
  reverse b := g.reverse (toggle g.swap b)
  shift b := -(orient (g.reverse (toggle g.swap b)) g.time⁻¹ * g.shift (toggle g.swap b))

theorem orient_cancel {n : ℕ} (b : Bool) {x : ZMod n} (h : IsUnit x) :
    orient b x * orient b x⁻¹ = 1 := by
  cases b
  · exact ZMod.mul_inv_of_unit x h
  · change -x * -x⁻¹ = 1
    rw [neg_mul_neg, ZMod.mul_inv_of_unit x h]

theorem recovered (g : Move) (h : Valid g) (x : Pair) :
    act (reverseMove g) (act g x) = x := by
  funext b j
  let e := g.reverse (toggle g.swap b)
  have ht := orient_cancel e h.1
  have hs : orient e g.phase⁻¹ * orient e g.phase = 1 :=
    (mul_comm _ _).trans (orient_cancel e h.2)
  change orient e g.phase⁻¹ * (orient e g.phase * x (toggle g.swap (toggle g.swap b))
    (orient e g.time * (orient e g.time⁻¹ * j + -(orient e g.time⁻¹ *
      g.shift (toggle g.swap b))) + g.shift (toggle g.swap b))) = x b j
  rw [toggle_twice, ← mul_assoc, hs, one_mul, mul_add, mul_neg,
    ← mul_assoc, ht, one_mul, ← mul_assoc, ht, one_mul, add_assoc, neg_add_cancel, add_zero]

theorem same_symm {x y : Pair} (p : Same x y) : Same y x := by
  obtain ⟨g, hg, rfl⟩ := p
  exact ⟨reverseMove g, ⟨unit_inverse hg.1, unit_inverse hg.2⟩, recovered g hg x⟩

theorem same_refl (x : Pair) : Same x x := by
  refine ⟨⟨1, 1, false, fun _ => false, fun _ => 0⟩, ⟨isUnit_one, isUnit_one⟩, ?_⟩
  funext b j
  simp [act, orient, toggle]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
