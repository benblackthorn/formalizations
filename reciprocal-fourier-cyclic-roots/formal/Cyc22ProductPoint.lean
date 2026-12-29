module

public import Cyc22ProductEvaluate

public section

/- Coordinate substitutions on all commutative complex algebras. -/
noncomputable section
namespace Cyc22.LengthInterface.Cycle
open scoped BigOperators Classical
variable {q : ℂ} {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- Chart assignment from prefix products, tail products and transformed tails. -/
@[expose] def chartAt (q : ℂ) (v : G → R) : Slot → R :=
  Sum.elim (pre v) (Sum.elim (tail v) (backwards q (tail v)))

/-- Cyclic word assignment from consecutive coordinate ratios. -/
@[expose] def wordAt (z : Slot → R) : G → R := ratio (readX z) (readD z)

theorem word_chart (q : ℂ) (v : G → R) (h : WordOK v) :
    wordAt (chartAt q v) = v :=
  ratio_pre v h.1

theorem chart_word (hq : IsPrimitiveRoot q 22) (z : Slot → R)
    (h : ChartOK q (readX z) (readD z) (readT z)) :
    chartAt q (wordAt z) = z := by
  funext i
  rcases i with i | (i | j)
  · exact congrFun (pre_ratio _ _ _ h) i
  · exact congrFun (tail_ratio hq _ _ _ h) i
  · exact congrFun (restore_frequency hq _ _ _ h) j

theorem map_word (f : R →ₐ[ℂ] S) (z : Slot → R) :
    (fun i => f (wordAt z i)) = wordAt (fun i => f (z i)) := by
  funext i
  exact map_mul f (readX z (i + 1)) (readD z i)

theorem map_chart (f : R →ₐ[ℂ] S) (q : ℂ) (v : G → R) :
    (fun i => f (chartAt q v i)) = chartAt q (fun i => f (v i)) := by
  funext i
  rcases i with i | (i | j)
  · change f (pre v i) = pre (fun k => f (v k)) i
    simp only [pre, run, map_prod]
  · change f (tail v i) = tail (fun k => f (v k)) i
    simp only [tail, run, map_prod]
  · change f (backwards q (tail v) j) = backwards q (tail (fun k => f (v k))) j
    simp only [backwards, invOrder, ft, ker, tail, run, map_mul, map_sum, map_prod,
      AlgHom.commutes]

end Cyc22.LengthInterface.Cycle
end
