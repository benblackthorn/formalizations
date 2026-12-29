module

public import RFT41C14SixSharedPrice

public section

/- Actual ordered 3+3 against 4+2. No tie factor on the triple side; the target majority bit is
physical. The high-overlap contribution is obtained from the rank bound. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

/-- Paired contributions to the defect count for the tied row layers. -/
def tieTariff : Tariff :=
  [(inside,flat),(farFee,markFee),(farFee,doubleFee),
   (oppFee,baseFee),(oppFee,bandFee true),(oppFee,bandFee false),
   (skewFee,bandFee true)]

theorem no_inside (sq : onSquare U V) (p : u U<3) :
    atKeys U inside=0 := by
  have no : ¬(minor U ⊆ major U) := by
    rw [← Seven.common_full,sq.1.sizes.2]
    exact not_le.mpr p
  simp only [atKeys,inside,accepts,tag,ite_eq_right no]

theorem no_shared (p : u U≠1) :
    atKeys U oppFee=0 ∧ atKeys U skewFee=0 := by
  have a : ¬Six.Opposite12 (major U) (minor U) := by
    rintro ⟨h,hit,_⟩
    apply p
    rw [u,hit,Finset.card_singleton]
  have b : ¬Six.Skew12 (major U) (minor U) := fun s => p (skew_share s).1
  constructor
  · simp only [atKeys,oppFee,accepts,tag,ite_eq_right a]
  · simp only [atKeys,skewFee,accepts,tag,ite_eq_right b]

theorem tie_price (hq : IsPrimitiveRoot q 14) (a : ApartRanks q) (g : SharedRanks q) :
    priced q 3 3 4 2 tieTariff := by
  intro U V us vs
  have sq : onSquare U V := ⟨us,vs⟩
  simp only [tieTariff,value,show atKeys V flat=1 by rfl,mul_one,add_zero]
  rcases (show u U=0 ∨ u U=1 ∨ 2≤u U by omega) with z|z|z
  · obtain ⟨op,sk⟩ := no_shared (U:=U) (by omega)
    simp only [no_inside sq (by omega),op,sk,zero_mul,add_zero,zero_add]
    exact a.price sq ((Seven.overlap_zero _ _).mp z)
  · simp only [no_inside sq (by omega),far_zero (U:=U) (by omega),zero_mul,zero_add]
    exact g.price sq z
  · obtain ⟨op,sk⟩ := no_shared (U:=U) (by omega)
    simp only [far_zero (U:=U) (by omega),op,sk,zero_mul,add_zero]
    have b := overlap_balance U
    have c := us.size
    unfold u at z
    exact double_room hq us vs (by decide) (by omega)

theorem tied_square (hq : IsPrimitiveRoot q 14) (a : ApartRanks q) (g : SharedRanks q) :
    block q 3 3 4 2=64386 := by
  rw [(tie_price hq a g).total (by decide) (by decide)]
  simp only [tieTariff,value,farFee,markFee,doubleFee,baseFee,inside_bill,flat_bill,
    coset_rows,count01,count02,countOpp,countSkew,dyad_rows,countBand]
  norm_num [Nat.choose]

end RF.T41.Fourteen.Rows.SixTally
