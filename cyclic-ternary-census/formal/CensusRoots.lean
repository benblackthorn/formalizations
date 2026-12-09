module

public import CensusStatements
public import Length47
public import EvenExamples
public import Length50Residues
public import PermutationCongruence
public import QuotientCharacters

public section

namespace Census

theorem inertCriterion : InertCriterion := by
  intro p inst hp a z ht hu hs hz hn
  rintro ⟨b, hb⟩
  apply TernaryMate.cyclic_no_mate hp a z ht hu hs _ _ ⟨b, (TernaryMate.native_iff a b).mpr hb⟩
  · convert hz using 2
    push_cast
    norm_num [residual, TernaryMate.eval, letter, TernaryMate.letter]
  · convert hn using 2
    push_cast
    norm_num [residual, TernaryMate.eval, letter, TernaryMate.letter]

private theorem digit_sum (m k : ℕ) :
    (∑ i ∈ Finset.range k, 3^i * (m / 3^i % 3)) = m % 3^k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ, Nat.mod_mul]

private theorem digits_injective {n : ℕ} [NeZero n] {x y : ℕ}
    (hx : x < 3 ^ n) (hy : y < 3 ^ n) (h : digits (n := n) x = digits y) : x = y := by
  have e : ∀ i < n, x / 3^i % 3 = y / 3^i % 3 := by
    intro i hi
    have he := congrArg ZMod.val (congrFun h (i : ZMod n))
    simpa only [digits, ZMod.val_natCast_of_lt hi, ZMod.val_natCast] using he
  calc
    x = x % 3^n := (Nat.mod_eq_of_lt hx).symm
    _ = ∑ i ∈ Finset.range n, 3^i * (x / 3^i % 3) := (digit_sum _ _).symm
    _ = ∑ i ∈ Finset.range n, 3^i * (y / 3^i % 3) :=
      Finset.sum_congr rfl (fun i hi => congrArg (3^i * ·) (e i (Finset.mem_range.mp hi)))
    _ = y := (digit_sum _ _).trans (Nat.mod_eq_of_lt hy)

set_option maxRecDepth 8192 in
private theorem catalogue_eq : inertWords =
    TernaryMate.excludedShores.map (fun v => v.point.digits) := rfl

private theorem catalogue_bound : inertWords.all (· < 3^47) = true := by decide +kernel

theorem inertCatalogue : InertCatalogue := by
  refine ⟨?_, ?_, ?_⟩
  · rw [catalogue_eq, List.length_map, TernaryMate.excludedShores_length]
  · apply List.Nodup.map_on
    · intro x hx y hy h
      exact digits_injective (of_decide_eq_true (List.all_eq_true.mp catalogue_bound x hx))
        (of_decide_eq_true (List.all_eq_true.mp catalogue_bound y hy)) h
    · rw [catalogue_eq]
      exact TernaryMate.excludedShores_distinct
  · intro w hw
    rw [catalogue_eq] at hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact TernaryMate.excludedShores_no_mate hv

theorem fibreFifty : FibreFifty := by
  intro u v hu hv
  exact AntipodalParity.FrameFifty.no_lift hu hv

theorem fibreFiftySix : FibreFiftySix := by
  intro u v hu hv
  exact AntipodalParity.FrameFiftySix.no_lift hu hv

end Census
