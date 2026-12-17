module

public import PSWeakBuildData
import PSUpperProofs

/-! Sharing suffix trees for a Boolean combination of lower-degree polynomials. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private theorem weak_of_coordinate {n m : ℕ} {P : Program n m} (hP : P.IsCoordinate) :
    P.IsWeak := by
  obtain ⟨i, query, disjoint⟩ := hP
  intro v _ hmem
  let z : V n := Pi.single (i v) 1
  have vanishes : P.strictPast v ≤ LinearMap.ker (LinearMap.applyₗ z) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, ⟨⟨reachable, path⟩, hne⟩, rfl⟩
    obtain ⟨w, edge, rest⟩ := path.cases_head.resolve_left hne
    have fresh : i u ≠ i v := fun heq =>
      Set.disjoint_left.mp (disjoint u w edge)
        ⟨u, ⟨reachable, Relation.ReflTransGen.refl⟩, heq⟩ ⟨v, rest, rfl⟩
    change P.query u z = 0
    rw [query, LinearMap.proj_apply]
    exact Pi.single_eq_of_ne fresh 1
  have hzero : P.query v z = 0 := vanishes hmem
  simp [query, z] at hzero

private theorem lower_residual_key (split : WeakResidualSplit) {p t d : ℕ}
    (f : Coeff (p + t) (d + 1)) :
    ∃ key : V p → V ((t + d) ^ d), Function.FactorsThrough (suffixResidual p t (eval f)) key := by
  have h := split p t 0 d (d + 1) (Nat.le_succ _) f
  rw [Nat.zero_add, one_mul] at h
  obtain ⟨key, L, hL, same⟩ := h
  refine ⟨key, ?_⟩
  intro x x' heq
  funext y
  simpa only [Fin.append_elim0, hL le_rfl, Pi.zero_apply, LinearMap.zero_apply, add_zero]
    using! same x x' y Fin.elim0 heq

/-- The joint record determines the residual of any Boolean combination, so sharing
one suffix tree per residual preserves the approximation error. -/
theorem weak_combination_build : WeakResidualSplit → WeakCombinationBuild := by
  intro split p t d b r f approx
  obtain ⟨polys, combine, error⟩ := approx
  let g : V (p + t) → F := fun z => combine (fun i => eval (polys i) z)
  choose key hkey using fun i => lower_residual_key (p := p) (t := t) split (polys i)
  let joint (x : V p) (i : Fin r) := key i x
  have factors : Function.FactorsThrough (suffixResidual p t g) joint := by
    intro x x' heq
    funext y
    exact congrArg combine (funext fun i => congrFun (hkey i (congrFun heq i)) y)
  obtain ⟨decode, hdecode⟩ := (Function.factorsThrough_iff _).mp factors
  have bound : Nat.card (Set.range (suffixResidual p t g)) ≤ 2 ^ (r * (t + d) ^ d) := by
    calc
      _ ≤ Nat.card (Set.range decode) := by
        rw [hdecode]
        exact Nat.card_mono (Set.finite_range _) (Set.range_comp_subset_range _ _)
      _ ≤ Nat.card (Fin r → V ((t + d) ^ d)) := Finite.card_range_le _
      _ = _ := by
        rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_zmod,
          ← pow_mul, Nat.mul_comm]
  obtain ⟨m, P, coord, run, size⟩ := coordinate_program_of_residuals p t _ g bound
  refine ⟨m, P, weak_of_coordinate coord, ?_, size⟩
  rw [programError, run]
  exact error

end PolynomialSums
