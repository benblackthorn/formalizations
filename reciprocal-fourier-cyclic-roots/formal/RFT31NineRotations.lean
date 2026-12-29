module

public import RFT31NineCompose

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

theorem rotations (x y : Pair) : ReaderSame x y ↔ Same x y := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    let f := { g with shift := fun b => orient (g.reverse b) g.time * g.shift b }
    refine ⟨f, hg, ?_⟩
    funext b j
    simp only [act, f, rotated, mul_add]
  · rintro ⟨g, hg, rfl⟩
    let f := { g with shift := fun b => (orient (g.reverse b) g.time)⁻¹ * g.shift b }
    refine ⟨f, hg, ?_⟩
    funext b j
    let a := orient (g.reverse b) g.time
    have h : a * a⁻¹ = 1 := ZMod.mul_inv_of_unit a (orient_unit _ hg.1)
    change orient (g.reverse b) g.phase *
      x (toggle g.swap b) (a * (j + a⁻¹ * g.shift b)) =
        orient (g.reverse b) g.phase * x (toggle g.swap b) (a * j + g.shift b)
    rw [mul_add, ← mul_assoc, h, one_mul]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
