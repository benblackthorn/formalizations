module

public import Cyc22ProductPoint
public import Cyc22ProductPresent

public section

/- Quotient maps in the indicated directions. The chart map uses
   frequency_unit, not an extra localization or a nonzero assumption. -/
noncomputable section
namespace Cyc22.LengthInterface.Cycle
open scoped BigOperators Classical
variable {q : ℂ}

/-- Classes of the word indeterminates in the cyclic quotient. -/
@[expose] def vGen : G → ProductOne := Present.gen wordRel
/-- Classes of the three variable families in the central chart quotient. -/
@[expose] def zGen (q : ℂ) : Slot → Critical q central := Present.gen (chartRel q central)

theorem vGen_ok : WordOK vGen :=
  (word_iff vGen).mp (Present.relations wordRel)

theorem zGen_ok (q : ℂ) : ChartOK q (readX (zGen q)) (readD (zGen q)) (readT (zGen q)) :=
  (chart_iff q (zGen q)).mp (Present.relations (chartRel q central))

/-- Algebra map from cyclic word classes to successive ratios in the chart. -/
@[expose] def intoChart (hq : IsPrimitiveRoot q 22) : ProductOne →ₐ[ℂ] Critical q central :=
  Present.lift wordRel (wordAt (zGen q))
    ((word_iff _).mpr (word_from_chart hq _ _ _ (zGen_ok q)))

/-- Algebra map from chart classes to products and transformed tails in the word ring. -/
@[expose] def intoWord (hq : IsPrimitiveRoot q 22) : Critical q central →ₐ[ℂ] ProductOne :=
  Present.lift (chartRel q central) (chartAt q vGen)
    ((chart_iff q _).mpr (chart_from_word hq vGen vGen_ok))

theorem intoChart_gen (hq : IsPrimitiveRoot q 22) (i : G) :
    intoChart hq (vGen i) = wordAt (zGen q) i := by
  unfold intoChart vGen
  exact Present.lift_gen wordRel (wordAt (zGen q))
    ((word_iff _).mpr (word_from_chart hq _ _ _ (zGen_ok q))) i

theorem intoWord_gen (hq : IsPrimitiveRoot q 22) (i : Slot) :
    intoWord hq (zGen q i) = chartAt q vGen i := by
  unfold intoWord zGen
  exact Present.lift_gen (chartRel q central) (chartAt q vGen)
    ((chart_iff q _).mpr (chart_from_word hq vGen vGen_ok)) i

theorem chart_identity (hq : IsPrimitiveRoot q 22) :
    (intoChart hq).comp (intoWord hq) = AlgHom.id ℂ (Critical q central) := by
  apply Present.hom_ext (chartRel q central)
  intro j
  change intoChart hq (intoWord hq (zGen q j)) = zGen q j
  rw [intoWord_gen]
  have he := map_chart (intoChart hq) q vGen
  have hv : (fun i => intoChart hq (vGen i)) = wordAt (zGen q) :=
    funext (intoChart_gen hq)
  rw [hv, chart_word hq (zGen q) (zGen_ok q)] at he
  exact congrFun he j

theorem word_identity (hq : IsPrimitiveRoot q 22) :
    (intoWord hq).comp (intoChart hq) = AlgHom.id ℂ ProductOne := by
  apply Present.hom_ext wordRel
  intro i
  change intoWord hq (intoChart hq (vGen i)) = vGen i
  rw [intoChart_gen]
  have he := map_word (intoWord hq) (zGen q)
  have hz : (fun j => intoWord hq (zGen q j)) = chartAt q vGen :=
    funext (intoWord_gen hq)
  rw [hz, word_chart q vGen vGen_ok] at he
  exact congrFun he i

/-- Mutually inverse algebra maps between the word and central chart presentations. -/
@[expose] def equivalence (hq : IsPrimitiveRoot q 22) : ProductOne ≃ₐ[ℂ] Critical q central :=
  AlgEquiv.ofAlgHom (intoChart hq) (intoWord hq) (chart_identity hq) (word_identity hq)

end Cyc22.LengthInterface.Cycle
end
