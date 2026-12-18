module

public import ConductorDescent.Interval.Small.Eight.Partition
import ConductorDescent.Interval.TernaryRows
import ConductorDescent.Interval.NineteenTime
import ConductorDescent.Interval.TriangleBounds
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The exceptional time group and its ternary example
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}


theorem signed (ho : Odd k) (least : 3 = k.minFac)
    (size : Fintype.card G = 8) (pair : (A,B) ∈ legendrePairs k G)
    (sa : rowSum A = -1 ∨ rowSum A = 1) (sb : rowSum B = -1 ∨ rowSum B = 1) :
    rowSum A = -1 ∧ rowSum B = -1 ∧ (IsCyclic G ∨ IsRow 3 A ∧ IsRow 3 B) := by
  have h := root_primitive 105 (by decide)
  have w : root 105 ^ 35 = root 3 := by
    unfold root
    rw [← Complex.exp_natCast_mul]
    congr 1
    norm_num
    ring
  obtain ⟨Q,_,_,C,cyc⟩ := chart size
  obtain ⟨s⟩ := lettering h w ho least size pair.1 sa
  obtain ⟨u⟩ := lettering h w ho least size pair.2.1 sb
  obtain ⟨l,r,alt⟩ := C.split_rows h ho least size pair sa sb s u
  exact ⟨l,r,alt.imp_left cyc⟩

theorem cyclic (ho : Odd k) (dv : 3 ∣ k) (size : Fintype.card G = 8)
    (pair : (A,B) ∈ normalizedPairs k G) (cy : IsCyclic G) :
    (legendrePairs 3 G).Nonempty ∧
    (¬ (Nonempty (G ≃* CyclicTime 8) ∧ 15 ∣ k) → IsRow 3 A ∧ IsRow 3 B) := by
  let e : G ≃* CyclicTime 8 := mulEquivOfCyclicCardEq (by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,size]
    simp [CyclicTime])
  refine ⟨⟨_,pull_pair e (Ternary.first_pair (root_primitive 3 (by decide))).1⟩,?_⟩
  intro away
  have no : ¬5 ∣ k := fun f => away ⟨⟨e⟩,(by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd dv f⟩
  have p : (A ∘ e.symm,B ∘ e.symm) ∈ normalizedPairs k (CyclicTime 8) :=
    ⟨pull_pair e.symm pair.1,(e.symm.toEquiv.sum_comp A).trans pair.2.1,
      (e.symm.toEquiv.sum_comp B).trans pair.2.2⟩
  rw [Triangles.ternary_without_five ho dv no] at p
  constructor
  · intro x
    simpa using p.1.1 (e x)
  intro x
  simpa using p.1.2.1 (e x)

end ConductorDescent.Interval.Small.EightSites
