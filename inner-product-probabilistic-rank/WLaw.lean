module

public import WalshRank
import Mathlib.MeasureTheory.Measure.Real

/-! # Finite support by grouping measurable error patterns -/

public section
noncomputable section
open Classical MeasureTheory

namespace WalshRank

/-- Compress a probability space of rank-bounded matrices by their entrywise error patterns. -/
theorem finite_law : FiniteLaw := by
  intro n r f ε Ω _ μ M hProb hRank hMeas hError
  let mask (ω : Ω) (x y : Word n) : Bool := decide (M ω x y ≠ (f x y : ℂ))
  let : Fintype (Set.range mask) := Fintype.ofFinite _
  let fiber (a : Set.range mask) : Set Ω := {ω | mask ω = a.val}
  let sample (a : Set.range mask) : Ω := a.property.choose
  have sampleMask (a : Set.range mask) : mask (sample a) = a.val :=
    a.property.choose_spec
  have measurableFiber (a : Set.range mask) : MeasurableSet (fiber a) := by
    have fiberEq : fiber a = ⋂ x, ⋂ y, {ω | mask ω x y = a.val x y} := by
      ext ω
      simp only [fiber, Set.mem_ofPred_eq, Set.mem_iInter, funext_iff]
    rw [fiberEq]
    refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => ?_
    cases ha : a.val x y with
    | false =>
      convert (hMeas x y).compl using 1
      ext ω
      simp [mask]
    | true => simpa [mask, ha] using hMeas x y
  have measurePartition (s : Set Ω) (hs : MeasurableSet s) :
      (∑ a, μ.real (fiber a ∩ s)) = μ.real s := by
    have unionEq : (⋃ a, fiber a ∩ s) = s := by
      ext ω
      constructor
      · intro h
        obtain ⟨a, hω⟩ := Set.mem_iUnion.mp h
        exact hω.2
      · intro h
        exact Set.mem_iUnion.mpr ⟨⟨mask ω, Set.mem_range_self ω⟩, rfl, h⟩
    have disjoint : Pairwise (fun a b => Disjoint (fiber a ∩ s) (fiber b ∩ s)) := by
      intro a b hab
      refine Set.disjoint_left.mpr fun ω ha hb => hab (Subtype.ext ?_)
      exact ha.1.symm.trans hb.1
    rw [← measureReal_iUnion_fintype disjoint (fun a => (measurableFiber a).inter hs), unionEq]
  refine ⟨Set.range mask, inferInstance, (fun a => μ.real (fiber a)), M ∘ sample,
    fun _ => measureReal_nonneg, ?_, fun a => hRank (sample a), ?_⟩
  · simpa using measurePartition Set.univ MeasurableSet.univ
  · intro x y
    let error : Set Ω := {ω | M ω x y ≠ (f x y : ℂ)}
    have errorOfFiber (a : Set.range mask) {ω : Ω} (hω : ω ∈ fiber a) :
        ω ∈ error ↔ sample a ∈ error := by
      have hmask : mask ω = mask (sample a) := hω.trans (sampleMask a).symm
      exact not_congr (by simpa [mask] using congrFun (congrFun hmask x) y)
    calc
      _ = ∑ a, μ.real (fiber a ∩ error) := by
        apply Finset.sum_congr rfl
        intro a _
        change (if M (sample a) x y = (f x y : ℂ) then 0 else μ.real (fiber a)) = _
        split
        · rename_i h
          have empty : fiber a ∩ error = ∅ := by
            apply Set.disjoint_iff_inter_eq_empty.mp
            exact Set.disjoint_left.mpr fun ω hω he => (errorOfFiber a hω).mp he h
          simp [empty]
        · rename_i h
          have full : fiber a ∩ error = fiber a :=
            Set.inter_eq_left.mpr fun _ hω => (errorOfFiber a hω).mpr h
          rw [full]
      _ = μ.real error := measurePartition error (hMeas x y)
      _ ≤ ε := hError x y

end WalshRank
