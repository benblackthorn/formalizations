module

public import ConductorDescent.SmallNorm.OutsideEdges
import ConductorDescent.SmallNorm.ThreeContact
import ConductorDescent.SmallNorm.InverseCounts

/-!
# Counting through the three-set on odd groups

An outside label with at most three hits per shift has the same count as
its inverse, hence even total. At fifteen and seventeen a separate
label from the first row forces the total through the three-set to
be divisible by five. The only positive option costs fifteen.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k m b s : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {w v : Fin 3 → ℕ} {Q : Finset ℂ}

private theorem even_three (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B)
    (odd : Odd (Fintype.card G)) {L : PowerPartition m A w} {R : PowerPartition m B v}
    (out : OutsideEdges L R b Q) {d : ℂ} (hd : d ∈ Q)
    (few : ∀ t, powerCount m d (rowBag (correctedList A B t)) ≤ 3) :
    2 ∣ ∑ t, powerCount m d (rowBag (correctedList A B t)) := by
  have ne := out.nonbase d hd
  apply even_inverse odd _ (away_identity hk hA hB ne)
  intro t
  have bound := few t⁻¹
  rw [inverse_count hk hA hB ne] at bound ⊢
  have := out.residue d hd _ (out.reversed d hd) t ((few t).trans_lt (by decide))
    (bound.trans_lt (by decide))
  have := few t
  omega

private theorem good_sizes (size : s = 5 ∨ s = 7) (e : Edge 3 3)
    (mem : e ∈ edges 3 3) (free : e ∉ (∅ : Finset (Fin 3 × Fin 3)).disjSum univ.offDiag) :
    let z := edgeSizes ![5, 5, s] ![3, s, 7] e
    (z.1 ≤ 5 ∨ z.2 ≤ 5) ∧ z.1 * z.2 % 5 = 0 := by
  revert e
  rcases size with rfl | rfl <;> decide

private theorem five_total (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B)
    (size : s = 5 ∨ s = 7)
    {L : PowerPartition m A ![5, 5, s]} {R : PowerPartition m B ![3, s, 7]}
    (out : OutsideEdges L R 11 Q) {d : ℂ} (hd : d ∈ Q)
    (few : ∀ t, powerCount m d (rowBag (correctedList A B t)) ≤ 6) :
    (∑ t, powerCount m d (rowBag (correctedList A B t))) % 5 = 0 := by
  let bad := (∅ : Finset (Fin 3 × Fin 3)).disjSum (univ : Finset (Fin 3)).offDiag
  have enough : (edges 3 3).card + bad.card < 2 * Q.card := by
    have := out.large
    have : (edges 3 3).card + bad.card = 18 := by decide
    omega
  obtain ⟨c, hc, e, he, free, eq, unique⟩ := light_fiber _ bad _ out.covered enough
  obtain ⟨S, T, _, counts, hits⟩ := edge_cuts hk hA hB L R he (out.nonbase c hc) eq unique
  have small := good_sizes size e he free
  rw [← counts] at small
  have cap (t) : powerCount m c (rowBag (correctedList A B t)) < 7 := by
    rw [hits]
    have := cuts_sizes S T t
    dsimp only at small
    omega
  have same := sum_residues _ _ (fun t => out.residue d hd c hc t
    ((few t).trans_lt (by decide)) (cap t))
  simp only [hits, cuts_sum] at same
  exact same.trans small.2

/-- Widths 5,5,s opposite 3,s,7, with s either five or seven. -/
theorem exclude_three (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B)
    (odd : Odd (Fintype.card G)) (size : s = 5 ∨ s = 7)
    (L : PowerPartition m A ![5, 5, s]) (R : PowerPartition m B ![3, s, 7])
    (Q : Finset ℂ) : ¬ OutsideEdges L R 11 Q := by
  intro out
  have loose : ¬ Q ⊆ eightEdges.image (edgeRatio L R) := by
    intro sub
    have := (card_le_card sub).trans (card_image_le.trans (by decide : eightEdges.card ≤ 8))
    have := out.large
    omega
  obtain ⟨d, hd, other⟩ := not_subset.mp loose
  obtain ⟨cap, cases⟩ := contact_count hk hA hB L R (out.nonbase d hd)
    (out.distinct d hd) other
  have five := five_total hk hA hB size out hd cap
  obtain ⟨t, pos⟩ := out.reached d hd
  have low := pos.trans_le (single_le_sum (f := fun i =>
    powerCount m d (rowBag (correctedList A B i))) (fun _ _ => Nat.zero_le _) (mem_univ _))
  dsimp only at cases
  rcases cases with zero | ⟨sum, few⟩ | h | h
  · omega
  · have := even_three hk hA hB odd out hd few
    omega
  all_goals omega

private theorem small_rectangle (e : Edge 3 3) (mem : e ∈ edges 3 3) (free : e ∉ eightEdges) :
    let z := edgeSizes ![5, 7, 7] ![3, 5, 11] e
    (z.1 ≤ 3 ∨ z.2 ≤ 3) ∧ ¬ 2 ∣ z.1 * z.2 := by
  revert e
  decide

/-- At nineteen the first companion has three, five and eleven sites.
An outside cycle would make each directed ratio unique. -/
theorem exclude_thirteen (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B)
    (odd : Odd (Fintype.card G)) (L : PowerPartition m A ![5, 7, 7])
    (R : PowerPartition m B ![3, 5, 11]) (Q : Finset ℂ) : ¬ OutsideEdges L R 13 Q := by
  intro out
  have enough : (edges 3 3).card + eightEdges.card < 2 * Q.card := by
    have := out.large
    have : (edges 3 3).card + eightEdges.card = 20 := by decide
    omega
  obtain ⟨c, hc, e, he, free, eq, unique⟩ := light_fiber _ eightEdges _ out.covered enough
  obtain ⟨S, T, _, counts, hits⟩ := edge_cuts hk hA hB L R he (out.nonbase c hc) eq unique
  have small := small_rectangle e he free
  rw [← counts] at small
  have cap (t) : powerCount m c (rowBag (correctedList A B t)) ≤ 3 := by
    rw [hits]
    have := cuts_sizes S T t
    dsimp only at small
    omega
  have even := even_three hk hA hB odd out hc cap
  simp only [hits, cuts_sum] at even
  exact small.2 even

end ConductorDescent.SmallNorm
