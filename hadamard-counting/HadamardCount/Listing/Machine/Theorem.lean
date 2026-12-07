/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Refinement
import HadamardCount.Listing.Machine.Proof.SecondSetupProof
import HadamardCount.Listing.Machine.Proof.FuelErasure
import HadamardCount.Listing.Machine.Proof.EliminationSetup
import HadamardCount.Listing.Machine.Proof.Selection
import HadamardCount.Listing.Machine.Proof.Numerators
import HadamardCount.Listing.Machine.Proof.GaussJordanProof
import HadamardCount.Listing.Machine.Proof.Certificate
import HadamardCount.Listing.Machine.Proof.PivotCopyProof
import HadamardCount.Listing.Machine.Proof.NodeTest
import HadamardCount.Listing.Machine.Proof.TraceScan
import HadamardCount.Listing.Machine.Proof.LeafCheck
import HadamardCount.Listing.Machine.Proof.SearchProof
public import HadamardCount.Listing.Meter.MeterTheorem
import Mathlib.Data.List.OfFn

/-!
# Theorem 5.1 on the listing machine

The machine inherits the output and space bounds from the functional program. The time
comparison retains one wide input charge. In the explicit bound every counted prefix
satisfies the entry bound of the input. The degree and value at one of the time polynomial
follow from its phase charges.
-/

namespace HadamardCount.Listing.Machine

open Instructions

/-- The time polynomial evaluated at each size triple, with its total degree bounded. -/
private def DegreeBound (f : ℕ → ℕ → ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ P : MvPolynomial (Fin 3) ℕ, P.totalDegree ≤ d ∧
    ∀ x y z, MvPolynomial.eval ![x, y, z] P = f x y z

private theorem degree_first : DegreeBound (fun x _ _ => x) 1 :=
  ⟨.X 0, (MvPolynomial.totalDegree_X 0).le, fun _ _ _ => by simp⟩

private theorem degree_second : DegreeBound (fun _ y _ => y) 1 :=
  ⟨.X 1, (MvPolynomial.totalDegree_X 1).le, fun _ _ _ => by simp⟩

private theorem degree_third : DegreeBound (fun _ _ z => z) 1 :=
  ⟨.X 2, (MvPolynomial.totalDegree_X 2).le, fun _ _ _ => by simp⟩

private theorem degree_const (c : ℕ) : DegreeBound (fun _ _ _ => c) 0 :=
  ⟨.C c, (MvPolynomial.totalDegree_C c).le, fun _ _ _ => by simp⟩

private theorem degree_add {f g : ℕ → ℕ → ℕ → ℕ} {d e : ℕ}
    (hf : DegreeBound f d) (hg : DegreeBound g e) :
    DegreeBound (fun x y z => f x y z + g x y z) (max d e) := by
  obtain ⟨P, hd, hP⟩ := hf
  obtain ⟨Q, he, hQ⟩ := hg
  exact ⟨P + Q, (MvPolynomial.totalDegree_add _ _).trans (max_le_max hd he),
    fun x y z => by simp [hP, hQ]⟩

private theorem degree_mul {f g : ℕ → ℕ → ℕ → ℕ} {d e : ℕ}
    (hf : DegreeBound f d) (hg : DegreeBound g e) :
    DegreeBound (fun x y z => f x y z * g x y z) (d + e) := by
  obtain ⟨P, hd, hP⟩ := hf
  obtain ⟨Q, he, hQ⟩ := hg
  exact ⟨P * Q, (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hd he),
    fun x y z => by simp [hP, hQ]⟩

private theorem degree_pow {f : ℕ → ℕ → ℕ → ℕ} {d k : ℕ} (hf : DegreeBound f d) :
    DegreeBound (fun x y z => f x y z ^ k) (k * d) := by
  obtain ⟨P, hd, hP⟩ := hf
  exact ⟨P ^ k, (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hd),
    fun x y z => by simp [hP]⟩

private theorem degree_weaken {f : ℕ → ℕ → ℕ → ℕ} {d e : ℕ}
    (h : DegreeBound f d) (hle : d ≤ e) : DegreeBound f e := by
  obtain ⟨P, hd, heval⟩ := h
  exact ⟨P, hd.trans hle, heval⟩

private class HasDegree (f : ℕ → ℕ → ℕ → ℕ) (d : outParam ℕ) : Prop where
  bound : DegreeBound f d

local instance : HasDegree (fun x _ _ => x) 1 := ⟨degree_first⟩
local instance : HasDegree (fun _ y _ => y) 1 := ⟨degree_second⟩
local instance : HasDegree (fun _ _ z => z) 1 := ⟨degree_third⟩
local instance (priority := low) (c : ℕ) : HasDegree (fun _ _ _ => c) 0 := ⟨degree_const c⟩

local instance {f g df dg} [HasDegree f df] [HasDegree g dg] :
    HasDegree (fun x y z => f x y z + g x y z) (max df dg) :=
  ⟨degree_add HasDegree.bound HasDegree.bound⟩

local instance {f g df dg} [HasDegree f df] [HasDegree g dg] :
    HasDegree (fun x y z => f x y z * g x y z) (df + dg) :=
  ⟨degree_mul HasDegree.bound HasDegree.bound⟩

local instance {f df} (k : ℕ) [HasDegree f df] :
    HasDegree (fun x y z => f x y z ^ k) (k * df) :=
  ⟨degree_pow HasDegree.bound⟩

private theorem degree_of_inst {f : ℕ → ℕ → ℕ → ℕ} {d e : ℕ} [HasDegree f d] (h : d ≤ e) :
    DegreeBound f e :=
  degree_weaken HasDegree.bound h

private theorem degree_wordBits : DegreeBound wordBits 2 := by
  unfold wordBits coreWidth
  exact degree_of_inst (by decide)

private theorem degree_setupTimePoly : DegreeBound Setup.timePoly 6 := by
  have : HasDegree wordBits 2 := ⟨degree_wordBits⟩
  unfold Setup.timePoly
  exact degree_of_inst (by decide)

private theorem degree_setupTimePoly_shift :
    DegreeBound (fun m n b => Setup.timePoly (m + n) n b) 6 := by
  have hw : DegreeBound (fun m n b => wordBits (m + n) n b) 2 := by
    unfold wordBits coreWidth
    exact degree_of_inst (by decide)
  have : HasDegree (fun m n b => wordBits (m + n) n b) 2 := ⟨hw⟩
  unfold Setup.timePoly
  exact degree_of_inst (by decide)

private theorem degree_coeffBits : DegreeBound Elimination.coeffBits 3 := by
  unfold Elimination.coeffBits
  exact degree_of_inst (by decide)

private theorem degree_elimTimePoly : DegreeBound Elimination.timePoly 24 := by
  have : HasDegree Elimination.coeffBits 3 := ⟨degree_coeffBits⟩
  unfold Elimination.timePoly Elimination.wordCharge Elimination.wordBits
    Elimination.quota Elimination.setup
  exact degree_of_inst (by decide)

private theorem degree_pivotCopyTime :
    DegreeBound (fun m n b => pivotCopyTime m (wordBits m n b)) 6 := by
  have : HasDegree wordBits 2 := ⟨degree_wordBits⟩
  unfold pivotCopyTime
  exact degree_of_inst (by decide)

private theorem degree_localWork : DegreeBound (fun m n _ => localWork m m n) 4 := by
  have : HasDegree (fun m n _ => coordWork m n) 1 := by
    unfold coordWork
    exact ⟨degree_of_inst (by decide)⟩
  unfold localWork nodeWork outputWork coordinateChecks pairChecks letterWork dotWork
  exact degree_of_inst (by decide)

private theorem degree_timePolynomial : DegreeBound timePolynomial 9 := by
  have : HasDegree wordBits 2 := ⟨degree_wordBits⟩
  have : HasDegree (fun m n _ => localWork m m n) 4 := ⟨degree_localWork⟩
  unfold timePolynomial
  exact degree_of_inst (by decide)

private theorem degree_pivotTimePoly : DegreeBound pivotTimePoly 9 := by
  have hw : DegreeBound (fun m n b => wordBits (m + n) n b) 2 := by
    unfold wordBits coreWidth
    exact degree_of_inst (by decide)
  have hl : DegreeBound (fun m n _ => localWork (m + n) (m + n) n) 4 := by
    have : HasDegree (fun m n _ => coordWork (m + n) n) 1 := by
      unfold coordWork
      exact ⟨degree_of_inst (by decide)⟩
    unfold localWork nodeWork outputWork coordinateChecks pairChecks letterWork dotWork
    exact degree_of_inst (by decide)
  have : HasDegree (fun m n b => wordBits (m + n) n b) 2 := ⟨hw⟩
  have : HasDegree (fun m n _ => localWork (m + n) (m + n) n) 4 := ⟨hl⟩
  unfold pivotTimePoly timePolynomial
  exact degree_of_inst (by decide)

private theorem degree_leafOpBound : DegreeBound (fun m n _ => Leaf.opBound m n) 4 := by
  have : HasDegree (fun _ n _ => Leaf.numCost n) 1 := by
    unfold Leaf.numCost Leaf.allCost; exact ⟨degree_of_inst (by decide)⟩
  have : HasDegree (fun _ n _ => Leaf.cellCost n) 1 := by
    unfold Leaf.cellCost; exact ⟨degree_of_inst (by decide)⟩
  have : HasDegree (fun _ n _ => Leaf.freshCost n n) 2 := by
    unfold Leaf.freshCost Leaf.allCost; exact ⟨degree_of_inst (by decide)⟩
  have : HasDegree (fun _ n _ => Leaf.boundCost n) 1 := by
    unfold Leaf.boundCost; exact ⟨degree_of_inst (by decide)⟩
  have : HasDegree (fun m n _ => Leaf.testCost m n n) 4 := by
    unfold Leaf.testCost Leaf.allCost; exact ⟨degree_of_inst (by decide)⟩
  have : HasDegree (fun m n _ => Leaf.outputOps m n n) 3 := by
    unfold Leaf.outputOps; exact ⟨degree_of_inst (by decide)⟩
  unfold Leaf.opBound
  exact degree_of_inst (by decide)

private theorem degree_leafTimePoly :
    DegreeBound (fun m n b => Leaf.leafTimePoly m n b (Elimination.coeffBits m n b)) 12 := by
  have : HasDegree Elimination.coeffBits 3 := ⟨degree_coeffBits⟩
  have : HasDegree (fun m n _ => Leaf.opBound m n) 4 := ⟨degree_leafOpBound⟩
  unfold Leaf.leafTimePoly Leaf.leafWordBits Leaf.accessOps coordWork
  exact degree_of_inst (by decide)

private theorem degree_workFactor :
    DegreeBound (fun _ n _ => Listing.Search.workFactor n) 1 := by
  unfold Listing.Search.workFactor RowScan.scanFactor
  exact degree_of_inst (by decide)

private theorem degree_programTimePolynomial : DegreeBound programTimePolynomial 24 := by
  have : HasDegree Setup.timePoly 6 := ⟨degree_setupTimePoly⟩
  have : HasDegree (fun m n b => Setup.timePoly (m + n) n b) 6 := ⟨degree_setupTimePoly_shift⟩
  have : HasDegree Elimination.timePoly 24 := ⟨degree_elimTimePoly⟩
  have : HasDegree (fun m n b => pivotCopyTime m (wordBits m n b)) 6 := ⟨degree_pivotCopyTime⟩
  have : HasDegree timePolynomial 9 := ⟨degree_timePolynomial⟩
  have : HasDegree pivotTimePoly 9 := ⟨degree_pivotTimePoly⟩
  have : HasDegree (fun m n b => Leaf.leafTimePoly m n b (Elimination.coeffBits m n b)) 12 :=
    ⟨degree_leafTimePoly⟩
  have : HasDegree (fun _ n _ => Listing.Search.workFactor n) 1 := ⟨degree_workFactor⟩
  unfold programTimePolynomial programTimePoly innerTime loopTime
  exact degree_of_inst (by decide)

public section

/-- A row-major record determines every matrix entry. -/
theorem rowMajor_injective (t n : ℕ) : Function.Injective (@rowMajor t n) := by
  have encode (A : ZMat t n) : rowMajor A = List.ofFn
      (fun k => A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := by
    rw [List.ofFn_mul]
    simp only [rowMajor, List.flatMap_def, List.finRange, List.map_ofFn]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext j
    have he : (finProdFinEquiv (i, j)).val = i.val * n + j.val := by
      change j.val + n * i.val = _
      ac_rfl
    simp only [← he, Fin.eta, Equiv.symm_apply_apply]
  intro A A' h
  rw [encode, encode] at h
  have he := List.ofFn_injective h
  ext i j
  simpa only [Equiv.symm_apply_apply] using congrFun he (finProdFinEquiv (i, j))

private theorem realizationMax_ge {t n j : ℕ} (D : Alphabet) (B : Option ℕ)
    (G : ZMat t t) (L : Fin j → Fin t) (hin : Function.Injective L) :
    (boundedRealizations (n := n) D B (G.submatrix L L)).ncard ≤ realizationMax n D B G := by
  classical
  have hj : j ≤ t := by simpa using Fintype.card_le_of_injective L hin
  exact Finset.le_sup (f := fun a : Σ i : Fin (t + 1), Fin i ↪ Fin t =>
    (boundedRealizations (n := n) D B (G.submatrix a.2 a.2)).ncard)
      (Finset.mem_univ ⟨⟨j, by omega⟩, ⟨L, hin⟩⟩)

private theorem realizationMax_pos {t : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ)
    (G : ZMat t t) : 1 ≤ realizationMax n D B G := by
  have h := realizationMax_ge (n := n) D B G Fin.elim0
    (Function.injective_of_subsingleton _)
  have hset : boundedRealizations (n := n) D B (G.submatrix Fin.elim0 Fin.elim0) =
      {0} := by
    ext A
    refine ⟨fun _ => Subsingleton.elim _ _, fun _ => ?_⟩
    exact ⟨Subsingleton.elim _ _, fun i => Fin.elim0 i⟩
  rw [hset, Set.ncard_singleton] at h
  exact h

/-- The explicit meter bound counts entry-bounded realizations of ordered principal
submatrices, including the empty principal submatrix. -/
theorem program_entryBounded_time {t n : ℕ} (D : Alphabet) (B : Option ℕ) (G : ZMat t t) :
    (program n D B G List.cons []).time ≤
      (2 * clippedBound D B G + 1)^n * realizationMax n D B G *
        programTimePolynomial t n (gramBits G) + boundSurcharge B := by
  let N := realizationMax n D B G
  let T := radix (clippedBound D B G)^n * N
  have hT : 1 ≤ T := Nat.mul_le_mul
    (Nat.one_le_pow _ _ (by unfold radix; omega)) (realizationMax_pos n D B G)
  have h := programTimePolynomial_entryBoundedTime D B G B
    (fun b hb => by subst B; exact (clippedBound_le_clip D _ G).trans (min_le_right _ _))
    (N := (N : ℝ)) (T := (T : ℝ))
    (fun j L hin => by exact_mod_cast realizationMax_ge (n := n) D B G L hin)
    (by push_cast [T]; exact le_rfl) (by exact_mod_cast hT) List.cons []
  exact_mod_cast h

private theorem boundSurcharge_eq (B : Option ℕ) : boundSurcharge B = 4 * boundTerm B := by
  cases B <;> rfl

private theorem time_comparison {R : Program} (h : Refines R)
    {t n : ℕ} {G : ZMat t t} {D : Alphabet} {B : Option ℕ} {k : ℕ}
    (hk : HaltsAt R (inputArray n D B G) k) :
    time R (inputArray n D B G) k + 3 * boundTerm B ≤ (program n D B G List.cons []).time := by
  obtain ⟨k', hk', _, hT, _⟩ := h t n G D B
  rwa [hk.unique hk']

private theorem time_transfer {R : Program} (h : Refines R)
    {t n : ℕ} {G : ZMat t t} {D : Alphabet} {B : Option ℕ} {k : ℕ}
    (hk : HaltsAt R (inputArray n D B G) k) {C : ℝ}
    (hT : ((program n D B G List.cons []).time : ℝ) ≤ C + (boundSurcharge B : ℝ)) :
    (time R (inputArray n D B G) k : ℝ) ≤ C + (boundTerm B : ℝ) := by
  have he := time_comparison h hk
  have hc : ((time R (inputArray n D B G) k : ℕ) : ℝ) +
      3 * (boundTerm B : ℝ) ≤ ((program n D B G List.cons []).time : ℝ) := by
    exact_mod_cast he
  rw [boundSurcharge_eq, Nat.cast_mul, Nat.cast_ofNat] at hT
  linarith

/-- The elimination instructions compute the optional pivot plan within the meter's bounds. -/
theorem elimination_contracts : EliminationContracts :=
  fun x => ⟨fuelErasure x, eliminationSetup x, selection x, proposalGrid_contract x,
    GaussJordan.contract x, numerators_contract x, certificate_contract x⟩

/-- The program R writes the metered program's records in order and meets its bounds,
with three finite-entry-bound reading charges to spare. -/
theorem listing_refines : Refines listingProgram :=
  refines firstSetup_contract elimination_contracts pivotCopy_contract secondSetup_contract
    nodeTest_contract rowScan_contract leaf_check_contract output_contract
    searchInduction searchRoot

/-- The explicit time bound for R uses the polynomial from the phase charges. -/
theorem listing_time_polynomial : ListingTimePolynomial programTimePolynomial := by
  obtain ⟨P, hP, evalP⟩ := degree_programTimePolynomial
  have hone : MvPolynomial.eval ![1, 1, 1] P = 15629016235066367666187 := by
    rw [evalP]
    rfl
  have hsmall : MvPolynomial.eval ![1, 1, 1] P < 2 ^ 74 := by
    rw [hone]
    norm_num
  refine ⟨P, hP, hone, hsmall, evalP, ?_⟩
  intro t n G D B k hk
  rw [evalP]
  have ht := (time_comparison listing_refines hk).trans (program_entryBounded_time D B G)
  rw [boundSurcharge_eq] at ht
  omega

/-- The program R satisfies all six clauses of Theorem 5.1. -/
theorem listing_program_theorem : ListingTheoremFor listingProgram := by
  obtain ⟨Ptime, _, _, _, evalTime, explicitTime⟩ := listing_time_polynomial
  obtain ⟨Pspace, evalSpace⟩ := programSpacePoly_poly.exists_mvPolynomial
  refine ⟨Ptime, Pspace, ?_, ?_, ?_, ?_, ?_, explicitTime⟩
  · intro t n G D B
    obtain ⟨k, hk, hr, _, _⟩ := listing_refines t n G D B
    obtain ⟨hn, hmem⟩ := program_correct n D B G
    refine ⟨k, hk, ?_, ?_⟩
    · rw [hr, List.nodup_reverse]
      exact hn.map (rowMajor_injective t n)
    · intro r
      rw [hr, List.mem_reverse, List.mem_map]
      exact ⟨fun ⟨A, ha, e⟩ => ⟨A, (hmem A).mp ha, e.symm⟩,
        fun ⟨A, ha, e⟩ => ⟨A, (hmem A).mpr ha, e.symm⟩⟩
  · intro t n G D B k hk
    obtain ⟨k', hk', _, _, hs⟩ := listing_refines t n G D B
    rw [hk.unique hk', evalSpace]
    exact hs.trans (program_space n D B G List.cons [])
  · intro K hK
    obtain ⟨C, _, hC⟩ := programTimePolynomial_perRowTime
      Counting.multiscale_per_row_bound K hK
    refine ⟨C, fun t n G D B hcap k hk => ?_⟩
    rw [evalTime]
    exact time_transfer listing_refines hk (hC t n D B G hcap List.cons [])
  · obtain ⟨C, _, hC⟩ := programTimePolynomial_finiteTime Counting.multiscale_per_row_bound
    refine ⟨C, fun t n G D B hD k hk => ?_⟩
    rw [evalTime]
    exact time_transfer listing_refines hk (hC t n D B G hD List.cons [])
  · intro K hK
    obtain ⟨C, _, hC⟩ := programTimePolynomial_traceTime
      Counting.multiscale_per_row_bound Counting.single_scale_trace_cap_bound K hK
    refine ⟨C, fun t n G D B hcap k hk => ?_⟩
    rw [evalTime]
    exact time_transfer listing_refines hk (hC t n D B G hcap List.cons [])

/-- Theorem 5.1 in its existential form, witnessed by the program R. -/
theorem listing_theorem : ListingTheorem :=
  ⟨listingProgram, listing_program_theorem⟩

end
end HadamardCount.Listing.Machine
