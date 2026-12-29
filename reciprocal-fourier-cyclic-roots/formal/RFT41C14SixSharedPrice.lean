module

public import RFT41C14SixReflectIn

public section

/- At a single shared input key, the zero-, one- and two-overlap target rank obligations are
pointwise. No other rank or population is an argument to this contraction. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

/-- Rank conditions by column overlap when row layers share one residue. -/
structure SharedRanks (q : ℂ) : Prop where
  none : ∀ U V, onSquare U V → u U=1 → Disjoint (major V) (minor V) →
    charged q U V (Six.Reflected10 (major U) (minor U) (major V) (minor V))
  one : ∀ U V, onSquare U V → u U=1 → v V=1 → actual q (U,V)=6
  two : ∀ U V, onSquare U V → u U=1 → v V=2 →
    charged q U V (Six.Shape12 (major U) (minor U) (major V) (minor V))

open RF.T41.Fourteen.Rows.Seven renaming tag_union → exclusive

theorem add12 (n : N.card=2) :
    tag (Six.Shape12 X Y M N) =
      oppFee X Y * bandFee true M N +
      (oppFee X Y * bandFee false M N + skewFee X Y * bandFee true M N) := by
  have p : Six.Scale12 M N 2 ↔ band true M N := by
    simpa only [show Seven.dial true=2 by decide] using (band_scale true (M:=M) n).symm
  have s : Six.Scale12 M N 4 ↔ band false M N := by
    simpa only [show Seven.dial false=4 by decide] using (band_scale false (M:=M) n).symm
  rw [Six.Shape12,p,s]
  rw [exclusive (A := Six.Opposite12 X Y ∧ (band true M N ∨ band false M N))
    (B := Six.Skew12 X Y ∧ band true M N)
        (fun a b => (skew_share b.1).2 a.1),tag_and,tag_and,
      exclusive (bands_separate n)]
  simp only [oppFee,bandFee,skewFee,accepts]
  ring

theorem base_zero (nz : v V≠0) : atKeys V baseFee=0 := by
  have no : ¬centred mid (major V) (minor V) := fun a =>
    nz ((Seven.overlap_zero _ _).mpr (apart_of_centred a))
  simp only [baseFee,atKeys,accepts,tag,ite_eq_right no]

theorem band_zero (l : Bool) (sq : onSquare U V) (ne : v V≠2) :
    atKeys V (bandFee l)=0 := by
  have no : ¬band l (major V) (minor V) := fun h =>
    ne (band_hits l sq.2.sizes.2 h)
  simp only [atKeys,bandFee,accepts,tag,ite_eq_right no]

theorem SharedRanks.price (g : SharedRanks q) (sq : onSquare U V) (hit : u U=1) :
    loss q U V =
      atKeys U oppFee * atKeys V baseFee +
      (atKeys U oppFee * atKeys V (bandFee true) +
      (atKeys U oppFee * atKeys V (bandFee false) +
       atKeys U skewFee * atKeys V (bandFee true))) := by
  have n := sq.2.sizes.2
  have bound := overlap_bound sq
  rcases (show v V=0 ∨ v V=1 ∨ v V=2 by omega) with z|z|z
  · have sep : Disjoint (major V) (minor V) := (Seven.overlap_zero _ _).mp z
    rw [(g.none U V sq hit sep).price sq,band_zero true sq (by omega),
       band_zero false sq (by omega)]
    simp only [mul_zero,add_zero]
    rw [show atKeys U oppFee=tag (Six.Opposite12 (major U) (minor U)) by rfl,
        show atKeys V baseFee=tag (centred mid (major V) (minor V)) by rfl,← tag_and]
    exact same_tag (frame10_iff sq.1.sizes.1 sq.1.sizes.2 n)
  · rw [base_zero (V:=V) (by omega),band_zero true sq (by omega),
       band_zero false sq (by omega)]
    change ((min U.card V.card-actual q (U,V):ℕ):ℤ)=_
    rw [sq.1.size,sq.2.size,g.one U V sq hit z]
    norm_num
  · rw [base_zero (V:=V) (by omega),mul_zero,zero_add,(g.two U V sq hit z).price sq]
    exact add12 n

end RF.T41.Fourteen.Rows.SixTally
