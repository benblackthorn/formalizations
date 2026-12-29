module

public import RFT31AnchorLift
public import RFT31GraphPlace

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed.Anchor

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {w x : ZMod n → ℂ} {ω : ℂ}

omit [NeZero n] in
/-- The prime is obtained under the actual ring of integers, not supplied
as a formal residue oracle. -/
theorem reach (hw : compatible K w) {q a m A : ℕ} (hq : q.Prime)
    (ha : 0 < a) (hn : n = q ^ a * m) (hm : ¬q ∣ m) {k l : ZMod n}
    (he : k.val % m = l.val % m) (hk : w k = (A : ℂ)) (hA : ¬q ∣ A) :
    Relation.EqvGen (edge K w) k l := by
  by_cases hkl : k = l
  · subst l
    exact Relation.EqvGen.refl _
  obtain ⟨P, hp, hP⟩ := prime_place K hq
  let : P.IsPrime := hp
  let : CharP (↥(integers K) ⧸ P) q := char_at hq P hp hP
  obtain ⟨U, V, hU, hV, hv⟩ := hw q a m hq ha hn P hp hP k l he
  have hu : U = (A : integers K) := by
    apply Subtype.ext
    change (U : ℂ) = (integers K).subtype (A : integers K)
    rw [hU, hk, map_natCast]
  apply Relation.EqvGen.rel
  refine ⟨hkl, q, a, m, hq, ha, hn, hm, he, P, hp, hP, U, V, hU, hV, hv, ?_⟩
  rw [hu, map_natCast]
  exact fun h => hA ((CharP.cast_eq_zero_iff _ q A).mp h)

omit [NeZero n] in
theorem by_origin (K : Subfield ℂ) (w : ZMod n → ℂ)
    (h : ∀ k, Relation.EqvGen (edge K w) 0 k) : connected K w :=
  fun k l => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h k)) (h l)

omit [NeZero n] in
theorem prime_power (hw : compatible K w) {p a A : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hn : n = p ^ a) (h0 : w 0 = (A : ℂ)) (hu : ¬p ∣ A) :
    connected K w := by
  apply by_origin
  intro k
  exact reach hw hp ha (hn.trans (mul_one _).symm) hp.not_dvd_one (by simp [Nat.mod_one]) h0 hu

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed.Anchor
