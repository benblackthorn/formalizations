module

public import Cyc22IntegralComplement

/-! The two parity polynomials imply membership in the actual ordered row set. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
  renaming even_zero → parity_zero

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open AdjFold.EvenCenter AdjFold.EvenCenter.Upper

variable {p : Masks} {Q : Quad} {f g : Digits} {c t d : F} {j : Jet}

/-- Combined alignment and coefficient conditions for a jet and its digit arrays. -/
structure Dossier (p : Masks) (Q : Quad) (j : Jet) (c : F) (f g : Digits) : Prop where
  aligned : Aligned p Q j.t j.d f g
  leading : Leading Q j.t j.r c f g
  orient_eq : j.c = orient c
  rows : Rows (cuts p.1 0) (cuts p.1 1) j.u j.v j.w j.A j.B j.E j.J
  product : Complement j.u j.v j.w j.A j.B j.D

theorem dossier (h : Aligned p Q t d f g) : ∃ j c, Dossier p Q j c f g := by
  obtain ⟨r, c, l⟩ := leading h.record.frames h.omitted
  obtain ⟨u, v, w, A, B, E, J, roots, _, _⟩ := traced h l
  obtain ⟨D, hc⟩ := roots.product h.record.layout.large
  exact ⟨⟨t, r, d, orient c, E, J, u, v, w, A, B, D⟩, c, h, l, rfl, roots, hc⟩

theorem Dossier.chart (h : Dossier p Q j c f g) : Chart j where
  fifth := h.leading.fifth
  avoided := h.leading.avoided h.aligned.omitted h.aligned.tracks.site_injective
  centered := h.aligned.centered
  active := h.rows.active h.aligned.record.layout.small
  phase := by
    rw [h.orient_eq, orient_square]
    exact h.leading.phase
  sign := by rw [h.orient_eq]; exact orient_sign c
  unit := h.rows.unit h.aligned.anchor
  coeff6 := h.product.sixth
  coeff5 := h.product.fifth
  coeff4 := h.product.fourth
  coeff3 := h.product.third

theorem Dossier.large (h : Dossier p Q j c f g) :
    LargeLaw f 0 j.u j.v j.w j.A j.B :=
  h.aligned.record.large 0 _ _ _ _ _ (fun x => (h.rows.large x).mp)

theorem Dossier.small (h : Dossier p Q j c f g) : SmallLaw g 0 j.E j.J :=
  h.aligned.record.small 0 _ _ (fun x => (h.rows.small x).mp)

theorem Dossier.readback (h : Dossier p Q j c f g) :
    Readback j (act (parityTurn c) p) := by
  constructor
  · intro i hi
    change i ∈ turn 0 p.1
    rw [turn_zero]
    dsimp only [rowValue] at hi
    by_cases hb : i.val % 2 = 0
    · rw [ite_eq_left hb] at hi
      apply cuts_at _ _ ((parity_zero i).mpr hb)
      apply (h.rows.large _).mpr
      linear_combination hi
    · rw [ite_eq_right hb] at hi
      apply cuts_at _ _ (parity_one hb)
      apply (h.rows.small _).mpr
      linear_combination hi
  · exact h.aligned.column h.leading j rfl rfl rfl h.orient_eq

theorem same_order (a : Decoder) (q : C22ProjectiveRoot) {p : Masks}
    (hp : p ∈ centered q) :
    ∃ (k : Spins) (Q : Quad) (j : Jet) (c : F) (f g : Digits),
      act k p ∈ centered q ∧ Dossier (act k p) Q j c f g ∧
      Chart j ∧ Readback j (act (parityTurn c + k) p) := by
  obtain ⟨k, R, t₀, d₀, f₀, g₀, hm, h⟩ := align a q hp
  obtain ⟨j₀, c₀, e⟩ := dossier h
  refine ⟨k, R, j₀, c₀, f₀, g₀, hm, e, e.chart, ?_⟩
  rw [act_add]
  exact e.readback

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
