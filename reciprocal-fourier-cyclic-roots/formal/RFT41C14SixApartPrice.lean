module

public import RFT41C14SixAddr02
public import RFT41C14SixTwelveShape

public section

/- The 00,01,02 rank hypotheses refer to every actual ordered mask in each cell. Only values
taken by the original complex matrix, no counts, occur in the hypotheses. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

/-- Parity sizes three and three against four and two. -/
@[expose] def onSquare (U V : Side) := shape 3 3 U ∧ shape 4 2 V
/-- Overlap size of the row mask layers. -/
@[expose] def u (U : Side) := (major U ∩ minor U).card
/-- Overlap size of the column mask layers. -/
@[expose] def v := @RF.T41.Fourteen.Rows.SixTally.u
/-- The two row layers have disjoint residue sets. -/
@[expose] def splitRows (U : Side) := Disjoint (major U) (minor U)
/-- Rank five under the indicated condition and six otherwise. -/
@[expose] def charged (q : ℂ) (U V : Side) (P : Prop) :=
  actual q (U,V)=if P then 5 else 6

theorem charged.price {P : Prop} (h : charged q U V P) (sq : onSquare U V) :
    loss q U V=tag P := by
  change ((min U.card V.card-actual q (U,V):ℕ):ℤ)=_
  unfold charged at h
  rw [sq.1.size,sq.2.size,h,tag]
  split_ifs <;> norm_num

/-- Rank conditions by column overlap for disjoint row layers. -/
structure ApartRanks (q : ℂ) : Prop where
  none : ∀ U V, onSquare U V → splitRows U → Disjoint (major V) (minor V) →
    actual q (U,V)=6
  one : ∀ U V, onSquare U V → splitRows U → v V=1 →
    charged q U V (Six.CosetRows (major U) (minor U) ∧ Six.Target01 (major V) (minor V))
  two : ∀ U V, onSquare U V → splitRows U → v V=2 →
    charged q U V (Six.CosetRows (major U) (minor U) ∧ Six.Target02 (major V) (minor V))

/-- Indicator of the complement of a triple with its mean adjoined. -/
@[expose] def farFee : Fee := accepts (centred Five.mean)
/-- Indicator of a pair encoded by a signed nonzero step. -/
@[expose] def markFee : Fee := accepts from01
/-- Indicator of a nested pair with the doubled images outside. -/
@[expose] def doubleFee : Fee := accepts from02

theorem overlap_bound (sq : onSquare U V) : v V ≤ 2 := by
  rw [v,← sq.2.sizes.2]
  exact Finset.card_le_card (fun i h => (Finset.mem_inter.mp h).2)

theorem far_eq (sep : splitRows U) : atKeys U farFee=tag (Six.CosetRows (major U) (minor U)) := by
  exact same_tag (row_iff (f:=Five.mean) (c:=3) (Five.mean_iff (minor U)) sep)

theorem far_zero (nz : u U≠0) : atKeys U farFee=0 := by
  have no : ¬centred Five.mean (major U) (minor U) := fun h =>
    nz ((Seven.overlap_zero _ _).mpr (apart_of_centred h))
  simp only [atKeys,farFee,accepts,tag,ite_eq_right no]

theorem mark_zero (ne : v V≠1) : atKeys V markFee=0 := by
  have no : ¬from01 (major V) (minor V) := fun h => ne (v01 h)
  simp only [atKeys,markFee,accepts,tag,ite_eq_right no]

theorem double_zero (sq : onSquare U V) (ne : v V≠2) : atKeys V doubleFee=0 := by
  have no : ¬from02 (major V) (minor V) := fun h => ne (v02 sq.2.sizes.2 h)
  simp only [atKeys,doubleFee,accepts,tag,ite_eq_right no]

theorem ApartRanks.price (g : ApartRanks q) (sq : onSquare U V) (sep : splitRows U) :
    loss q U V=atKeys U farFee * atKeys V markFee +
      atKeys U farFee * atKeys V doubleFee := by
  have bound := overlap_bound sq
  have n := sq.2.sizes.2
  rcases (show v V=0 ∨ v V=1 ∨ v V=2 by omega) with z|z|z
  · have r := g.none U V sq sep ((Seven.overlap_zero _ _).mp z)
    rw [mark_zero (V:=V) (by omega),double_zero sq (by omega)]
    change ((min U.card V.card-actual q (U,V):ℕ):ℤ)=_
    rw [sq.1.size,sq.2.size,r]
    norm_num
  · have a : atKeys V markFee=tag (Six.Target01 (major V) (minor V)) :=
      same_tag (target01_iff (M:=major V) n)
    rw [double_zero sq (by omega),mul_zero,add_zero,far_eq sep,a,← tag_and]
    exact (g.one U V sq sep z).price sq
  · have a : atKeys V doubleFee=tag (Six.Target02 (major V) (minor V)) :=
      same_tag (target02_iff n z)
    rw [mark_zero (V:=V) (by omega),mul_zero,zero_add,far_eq sep,a,← tag_and]
    exact (g.two U V sq sep z).price sq

end RF.T41.Fourteen.Rows.SixTally
