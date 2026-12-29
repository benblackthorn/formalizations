module

public import RFT31TurnOrbit
public import RFT31TurnChoice
public import RFT31AnchorClique

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}

variable {p q b : ℕ} {k l : ZMod n}

theorem Model.membership (D : Model K ω B) (hω : IsPrimitiveRoot ω n)
    (hb : fixedOrder B 3) (j : ZMod n) : profile ω B j ∈ K := by
  rw [← read_coe D hω hb j]
  exact (readW D j).property.1

omit [NeZero n] in
theorem Model.base (D : Model K ω B) : ω ∈ K := by
  rw [← D.hz]
  exact D.z.property.1

theorem Model.compatible (D : Model K ω B) (hω : IsPrimitiveRoot ω n)
    (hb : fixedOrder B 3) : Anchor.compatible K (profile ω B) :=
  Anchor.individual hω D.base (fixed_torsion hb) (D.membership hω hb)

theorem alias_eq (D : Model K ω B) (hω : IsPrimitiveRoot ω n) (hb : fixedOrder B 3)
    (hq : q.Prime) (hb' : 0 < b) (hn : n = q ^ b * p)
    (he : k.val % p = l.val % p)
    (P : Ideal (integers K)) (hp : P.IsPrime) (hP : (q : integers K) ∈ P) :
    Ideal.Quotient.mk P (readW D k) = Ideal.Quotient.mk P (readW D l) := by
  obtain ⟨U,V,hu,hv,h⟩ := D.compatible hω hb q b p hq hb' hn P hp hP k l he
  rw [show readW D k = U from Subtype.ext ((read_coe D hω hb k).trans hu.symm),
      show readW D l = V from Subtype.ext ((read_coe D hω hb l).trans hv.symm)]
  exact h

theorem nonedge (D : Model K ω B) (hω : IsPrimitiveRoot ω n) (hb : fixedOrder B 3)
    (hq : q.Prime) (hb' : 0 < b) (hn : n = q ^ b * p) (hp : ¬q ∣ p)
    (he : k.val % p = l.val % p)
    (hnone : ¬Relation.EqvGen (edge K (profile ω B)) k l) :
    silent q (readW D k) := by
  intro P hi hqP
  by_contra hbad
  have hne : k ≠ l := by
    intro h
    subst l
    exact hnone (Relation.EqvGen.refl _)
  apply hnone
  exact Relation.EqvGen.rel _ _ ⟨hne,q,b,p,hq,hb',hn,hp,he,P,hi,hqP,readW D k,
    readW D l,read_coe D hω hb _,read_coe D hω hb _,alias_eq D hω hb hq hb' hn he P hi hqP,
    fun h => hbad ((Ideal.Quotient.eq_zero_iff_mem (I := P)).mp h)⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
