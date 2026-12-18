module

public import ConductorDescent.Statements.SmallPrimes
import ConductorDescent.Interval.HeightExamples
import ConductorDescent.Interval.Coefficients

/-!
# All three shapes occur on a fixed pair of binary words
-/

public section

namespace ConductorDescent.Interval.SevenSites

open BinaryHeights

private def blockAt (k : Fin 3) (b : Bool) (x : Time) : Option (Fin 3) :=
  match k with
  | 0 => ![some 1,some 2,some 1,some 0,some 0,some 2,none] x.toAdd
  | 1 => mark b x
  | 2 => if b then ![some 0,some 1,some 0,some 2,some 1,some 2,none] x.toAdd
         else ![some 0,none,some 0,some 1,some 1,some 2,some 2] x.toAdd

private def level (k : Fin 3) (b : Bool) (x : Time) : ℤ :=
  (blockAt k b x).elim 0 (movingHeights (k.val+1))

private def rows (k : Fin 3) : SiteHeights Time := (level k false,level k true)

private def slotTable (k : Fin 3) (b : Bool) (i : Option Time) : Option (Fin 3) × Bool :=
  i.elim (none,false) fun x => (blockAt k b x,bit b x)

private theorem bij : ∀ k b, Function.Bijective (slotTable k b) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

private theorem cycles (k : Fin 3) (b : Bool) :
    CycleHeights 2 (W b) (level k b) (movingHeights (k.val+1)) := by
  let e := ((Equiv.ofBijective (slotTable k b) (bij k b)).trans
    ((Equiv.refl _).prodCongr letters)).symm
  refine ⟨e,rfl,?_⟩
  have point (y) : completedRow (W b) (e y) = y.2.val ∧
      (e y).elim 0 (level k b) = y.1.elim 0 (movingHeights (k.val+1)) := by
    obtain ⟨i,rfl⟩ := e.symm.surjective y
    rw [e.apply_symm_apply]
    cases i <;> exact ⟨rfl,rfl⟩
  exact fun i z => point (i,z)

private theorem finite_check : ∀ k : Fin 3, ∀ t : Time, t ≠ 1 → ∀ a b,
    bin (rows k) t (-1) a = bin (rows k) t (-1) b ∧
    bin (rows k) t 0 a = bin (rows k) t 0 b ∧
    bin (rows k) t 1 a = bin (rows k) t 1 b := by decide +kernel

private theorem bounds : ∀ k t i, -1 ≤ heightDifference (rows k) t i ∧
    heightDifference (rows k) t i ≤ 1 := by decide +kernel

private theorem preserves (k : Fin 3) : PreservesPooledLags P (rows k) := by
  apply (preserves_iff Nat.prime_two success.1).mpr
  intro t ne d x hx y hy
  obtain ⟨u,rfl⟩ := both hx
  obtain ⟨v,rfl⟩ := both hy
  rw [lookup,lookup]
  by_cases h : d < -1 ∨ 1 < d
  · have empty (b) : bin (rows k) t d b = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
      intro i mem
      have hd := (Finset.mem_filter.mp mem).2.1
      have hi := bounds k t i
      omega
    rw [empty,empty]
  obtain ⟨neg,z,pos⟩ := finite_check k t ne u v
  rcases (show d = -1 ∨ d = 0 ∨ d = 1 by omega) with rfl|rfl|rfl <;> assumption

end ConductorDescent.Interval.SevenSites

namespace ConductorDescent

open ConductorDescent.Interval
open ConductorDescent.Interval.SevenSites ConductorDescent.Interval.BinaryHeights

/-- Each choice of the number of moving cycles is attained on these same words. -/
theorem binary_examples :
  let P : OrderedRows (CyclicTime 7) :=
    (fun x => ![-1, -1, 1, 1, -1, 1, -1] x.toAdd,
     fun x => ![-1, -1, 1, -1, 1, 1, -1] x.toAdd)
  let F : Fin 3 → SiteHeights (CyclicTime 7) :=
    ![(fun x => ![0, 0, 0, 1, 1, 0, 0] x.toAdd,
       fun x => ![0, 0, 0, 1, 1, 0, 0] x.toAdd),
      (fun x => ![0, 0, 1, 0, 1, 1, 1] x.toAdd,
       fun x => ![0, 1, 1, 1, 0, 1, 0] x.toAdd),
      (fun x => ![1, 0, 1, 1, 1, 1, 1] x.toAdd,
       fun x => ![1, 1, 1, 1, 1, 1, 0] x.toAdd)]
  P ∈ normalizedPairs 2 (CyclicTime 7) ∧
    ∀ k : Fin 3,
      let a := movingHeights (k.val + 1)
      CycleHeights 2 P.1 (F k).1 a ∧ CycleHeights 2 P.2 (F k).2 a ∧
      (∀ d : ℕ, (∀ i, (d : ℤ) ∣ a i) → d = 1) ∧ PreservesPooledLags P (F k) := by
  intro Q F
  have words : Q = P := printed_words
  have heights : ∀ k, F k = rows k := by
    intro k
    apply Prod.ext <;> exact funext (by decide +revert)
  rw [words]
  refine ⟨success.1, ?_⟩
  intro k
  rw [heights]
  refine ⟨SevenSites.cycles k false, SevenSites.cycles k true, ?_, preserves k⟩
  intro d all
  have one := all 0
  simp [movingHeights] at one
  simpa using Int.natAbs_dvd_natAbs.mpr one

end ConductorDescent
