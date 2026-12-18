module

public import ConductorDescent.Statements.NineteenAgreements
public import ConductorDescent.Boundary.Splitting
import ConductorDescent.SmallNorm.SevenRows
import ConductorDescent.Support.Nineteen.SignTypes
import ConductorDescent.Support.Nineteen.CompanionCompletions
import ConductorDescent.Support.Nineteen.AgreementFloor
import ConductorDescent.Support.Nineteen.RepeatedBounds
import ConductorDescent.Support.Nineteen.SingleNineteen
import ConductorDescent.Further.Range.Extraction
import Mathlib.Tactic.NormNum.Prime

/-!
# Two rows with a vanishing first sum, and one full cycle
-/

public section

namespace ConductorDescent.Examples.AtNineteen

open Statements Statements.Order19 Boundary Finset
open scoped Classical

/-- A spatial realization, with repetitions at distinct sites. -/
theorem place (X : Multiset ℂ) (len : X.card = 19) : ∃ A : Row, rowBag A = X := by
  have e : Fintype.card Time = Fintype.card (Fin X.toList.length) := by
    rw [size_time,Fintype.card_fin,Multiset.length_toList,len]
  let f := Fintype.equivOfCardEq e
  refine ⟨X.toList.get ∘ f,?_⟩
  rw [rowBag,← Multiset.map_map,Multiset.map_univ_val_equiv,Fin.univ_val_map,
    List.ofFn_get,Multiset.coe_toList]

theorem place_part (X : Multiset ℂ) (len : X.card ≤ 19) :
    ∃ B : Row, ∃ S, atSites B S = X := by
  obtain ⟨B,h⟩ := place (X + Multiset.replicate (19 - X.card) 1)
    (by rw [Multiset.card_add,Multiset.card_replicate]; omega)
  have sub : X ≤ rowBag B := by rw [h]; exact le_self_add
  obtain ⟨S,_,eq⟩ := Further.Range.realize_part (S := univ) B sub
  exact ⟨B,S,eq⟩

theorem alphabet {k : ℕ} {A : Row} (h : AllLetters k (rowBag A)) : IsRow k A :=
  fun x => h _ (Multiset.mem_map_of_mem _ (mem_univ_val x))

theorem root_block {p k : ℕ} (pp : p.Prime) (dv : p ∣ k) :
    AllLetters k (cycleBag p 1) :=
  fun _ hz => letter_of_dvd dv ((cycle_power pp hz).trans (one_pow _))

local notation "S₀" => ({0,1,3} : Finset (Fin 7))

theorem triple : DifferenceTriple S₀ := by
  exact ⟨by decide,by decide +kernel,0,1,by decide,by decide⟩

/-- The first row has lengths 5,7,7. The second uses the four other
seventh roots and three copies of the same pentagon. -/
theorem pair_of_inventories :
    ∃ A B : Row, IsRow 35 A ∧ IsRow 35 B ∧ VanishingRow 35 A ∧
      ThreePentagons S₀ B 1 1 1 := by
  obtain ⟨A,hA⟩ := place (cycleBag 5 1 + (cycleBag 7 1 + cycleBag 7 1))
    (by simp [card_cycleBag])
  obtain ⟨B,hB⟩ := place (seventhBag S₀ᶜ +
    (cycleBag 5 1 + (cycleBag 5 1 + cycleBag 5 1)))
    (by rw [Multiset.card_add,SmallNorm.seventh_card,card_compl,
      Fintype.card_fin,triple.1]; simp [card_cycleBag])
  have f := root_block (by decide : Nat.Prime 5) (by decide : 5 ∣ 35)
  have s := root_block (by decide : Nat.Prime 7) (by decide : 7 ∣ 35)
  refine ⟨A,B,alphabet ?_,alphabet ?_,⟨by decide,by decide,1,one_pow _,1,one_pow _,
    1,one_pow _,hA⟩,hB⟩
  · rw [hA]
    intro z hz
    simp only [Multiset.mem_add,or_self] at hz
    exact hz.elim (f _) (s _)
  rw [hB]
  intro z hz
  simp only [Multiset.mem_add,or_self] at hz
  exact hz.elim (SmallNorm.seventh_letters (by decide) _ _) (f _)

/-- The lower and upper estimates depend on different hypotheses.
No pair hypothesis is needed for this lower estimate. -/
theorem repeated_pentagon :
    ∃ A B : Row, IsRow 35 A ∧ IsRow 35 B ∧ VanishingRow 35 A ∧
      ThreePentagons S₀ B 1 1 1 ∧ PrimePartition 35 (rowBag B + seventhBag S₀) ∧
      B₂ 35 S₀ B ∧ 162 ≤ totalAgreements A B ∧
      (ratioLabels A B).encard ≤ 9 := by
  obtain ⟨A,B,hA,hB,van,three⟩ := pair_of_inventories
  have order : Odd 35 := by decide
  have least : 5 = Nat.minFac 35 := by norm_num
  have floor := agreement_floor_at_nineteen 35 order least A B hA hB van _ triple 1
    (one_pow _) three
  have labels := repeated_block_bounds_at_nineteen.2 35 order least A B hA hB van _ triple
    1 (one_pow _) three
  have sum : rowSum B = (seventhBag S₀ᶜ).sum := by
    change (rowBag B).sum = _
    rw [ThreePentagons] at three
    rw [three,Multiset.sum_add,Multiset.sum_add,Multiset.sum_add,cycle_sum (by decide)]
    simp
  have completed := (companion_completions_at_nineteen 35 order least (by decide)
    _ triple B hB).2 sum
  exact ⟨A,B,hA,hB,van,three,completed.2.1,⟨1,one_pow _,1,one_pow _,1,one_pow _,three⟩,floor.2.2.2,
    labels.2.2.2.2⟩

/-- Removing the nineteenth part turns every letter of the full cycle into one. -/
theorem collapse_nineteen :
    ∃ A : Row, IsRow 95 A ∧ rowSum A = 0 ∧
      ‖rowSum (deletePrimary 95 19 ∘ A)‖ ^ 2 = (19 : ℝ) ^ 2 := by
  obtain ⟨A,h⟩ := place (cycleBag 19 1) (card_cycleBag 19 1)
  have row : IsRow 95 A := alphabet (by rw [h]; exact root_block (by decide) (by decide))
  refine ⟨A,row,?_,?_⟩
  · change (rowBag A).sum = 0
    rw [h,cycle_sum (by decide)]
  exact (vanishing_inventories_at_nineteen 95 (by decide) (by norm_num)).2.1 (by decide)
    A 1 (one_pow _) h

end ConductorDescent.Examples.AtNineteen
