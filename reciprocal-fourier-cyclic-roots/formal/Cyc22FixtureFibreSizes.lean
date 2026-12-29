module

public import Cyc22FixtureOrigins

public section

/- Original ordered pairs; no orientation quotient in this file.
The rectangles of parameters are counted symbolically, not by decide. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover

variable {S P : Finset Mask} {m d : Stat}

theorem Origin.read {X : Nine} {s : Bool} {u v : ℕ} (o : Origin X s u v)
    (reads : Reads m d) {w : Shore} (hw : Motion w X) :
    w.card=9 ∧ m w=u ∧ d w=v := by
  obtain ⟨h1,h2,h3⟩ := Motion.profile reads o.rigid.inj hw
  exact ⟨h1,h2.trans o.long,h3.trans o.repeated⟩

theorem product_fibre {X Y : Nine} {s : Bool} {n : ℕ} {f : Fin n → G}
    (shape : ∀ w, w ∈ S ↔ w.1.card = 9 ∧ w.2.card = 9)
    (reads : Reads m d) (row : Origin X false 8 1) (col : Origin Y s 5 0)
    (rays : Rays s f) :
    fibre m d S X Y = strip X slope ×ˢ strip Y f := by
  classical
  apply Finset.ext
  intro w
  rw [fibre,Finset.mem_filter,Finset.mem_product,
    strip_mem row.rigid all_rays,strip_mem col.rigid rays]
  constructor
  · exact fun h => h.2.2.2
  · rintro ⟨hu,hv⟩
    obtain ⟨us,um,ud⟩ := row.read reads hu
    obtain ⟨vs,vm,vd⟩ := col.read reads hv
    refine ⟨(shape w).mpr ⟨us,vs⟩,?_,?_,hu,hv⟩
    · unfold Fits
      rw [um,vd,vs,ud,vm]
      decide
    · unfold Front
      rw [um,vm]
      decide

theorem product_card {X Y : Nine} {s : Bool} {n : ℕ} {f : Fin n → G}
    (shape : ∀ w, w ∈ S ↔ w.1.card = 9 ∧ w.2.card = 9)
    (reads : Reads m d) (row : Origin X false 8 1) (col : Origin Y s 5 0)
    (rays : Rays s f) : (fibre m d S X Y).card = (10*22)*(n*22) := by
  rw [product_fibre shape reads row col rays,Finset.card_product,
    strip_card row.rigid all_rays,strip_card col.rigid rays]

theorem three_cards (shape : ∀ w, w ∈ S ↔ w.1.card = 9 ∧ w.2.card = 9)
    (reads : Reads m d) :
    (fibre m d S U V).card = 24200 ∧
    (fibre m d S OuterAP.X OuterAP.Y).card = 48400 ∧
    (fibre m d S Skew.X Skew.Y).card = 48400 := by
  refine ⟨?_,?_,?_⟩
  · rw [product_card shape reads rowA colA half_rays]
  · rw [product_card shape reads rowB colB all_rays]
  · rw [product_card shape reads rowC colC all_rays]

theorem exact_profile_iff {K : Type} [Field K] [CharZero K]
    {q : K} (hq : IsPrimitiveRoot q 22) (r : Readout q m d S P)
    (reads : Reads m d) :
    ((directed m P).card = 121000 ∧ (both m P).card = 242000) ↔
      Necessary q m d S := by
  obtain ⟨ha,hb,hc⟩ := three_cards r.shape reads
  exact fibre_cards_iff hq r ha hb hc

end Cyc22.Eleven.Fixture.Transport.Cover
end
