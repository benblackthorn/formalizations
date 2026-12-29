module

public import RFT31LastActual

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open CongruenceTorus HalfGuard AnchorSlot

variable {ξ u t ω : ℂ} {a p m k : ℕ} {S : Finset Label} {q : ℤ} {i : Fin 29} {b : Bool}

theorem relabel {η : ℂ} (hw : IsPrimitiveRoot ω 26) (hy : IsPrimitiveRoot η 26)
    {r : ℕ} (hs : obstruction (individual i b u ω t) S r) :
    ∃ T, obstruction (individual i b u η t) T r := by
  obtain ⟨g, _, hg⟩ := hy.eq_pow_of_pow_eq_one hw.pow_eq_one
  let f (k : Label) : Label := ((g*k.val : ℕ) : Label)
  have powers (k : Label) : η^(f k).val = ω^k.val := by
    rw [show f k = ((g*k.val : ℕ) : Label) from rfl, ZMod.val_natCast,
      periodic hy.pow_eq_one, pow_mul, hg]
  have hi : Function.Injective f := by
    intro k l h
    apply ZMod.val_injective 26
    apply hw.pow_inj k.val_lt l.val_lt
    rw [← powers k, ← powers l, h]
  let e : Label ↪ Label := ⟨f,hi⟩
  obtain ⟨hn, hp, ha, hb, he⟩ := hs
  refine ⟨S.map e, Finset.map_nonempty.mpr hn, ?_, ha, hb, ?_⟩
  · intro hh
    have hlt := Finset.card_lt_card
      (show S ⊂ Finset.univ from ⟨Finset.subset_univ _, fun h =>
        hp (Finset.Subset.antisymm (Finset.subset_univ _) h)⟩)
    rw [← hh, Finset.card_map] at hlt
    exact (lt_irrefl _ hlt)
  · rw [Finset.sum_map, ← he]
    refine Finset.sum_congr rfl ?_
    intro k _
    change individual i b u η t (f k) = _
    rw [as_lags hy, as_lags hw]
    simp only [profile, transform, character, powers]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
