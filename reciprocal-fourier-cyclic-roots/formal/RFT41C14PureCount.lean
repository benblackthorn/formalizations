module

public import RFT41C14PureRank
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases

public section

/- Double count the *missing* even keys, without classifying any actual shore. -/
noncomputable section
namespace RF.T41.Fourteen.Rows
open RF.T41.Fourteen.Newton
open scoped Classical

/-- Set of all even labels modulo fourteen. -/
@[expose] def E : Side := layer Finset.univ false

theorem mem_E (i : Label) : i ∈ E ↔ bit i = false := by simp [E,layer]

theorem E_card : E.card = 7 := by
  have a := width_cap Finset.univ false
  have b := width_cap Finset.univ true
  have c := width_sum Finset.univ false
  rw [Finset.card_univ,ZMod.card] at c
  change width Finset.univ false + width Finset.univ true = 14 at c
  change width Finset.univ false = 7
  omega

theorem in_E (V : Side) : packed V ⊆ E :=
  fun i hi => (mem_E i).mpr ((packed_mem V i).mp hi).1

/-- A subset joined with its image under the twin permutation. -/
@[expose] def both (D : Side) : Side := D ∪ D.map twin.toEmbedding

theorem mem_both (i : Label) (D : Side) :
    i ∈ both D ↔ i ∈ D ∨ twin i ∈ D := by
  rw [both,Finset.mem_union,Finset.mem_map]
  constructor
  · rintro (h|⟨j,hj,h⟩)
    · exact Or.inl h
    · change twin j = i at h
      subst i
      rw [twin_twin]
      exact Or.inr hj
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr ⟨twin i,h,twin_twin i⟩

theorem both_card (D : Side) (hd : D ⊆ E) : (both D).card = 2*D.card := by
  have sep : Disjoint D (D.map twin.toEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨j,hj,h⟩ := Finset.mem_map.mp hj
    change twin j = i at h
    have a := (mem_E i).mp (hd hi)
    have b := (mem_E j).mp (hd hj)
    rw [← h,twin_bit,b] at a
    simp at a
  rw [both,Finset.card_union_of_disjoint sep,Finset.card_map,two_mul]

theorem covers (V D : Side) (hd : D ⊆ E) :
    V ⊆ both D ↔ packed V ⊆ D := by
  constructor
  · intro h i hi
    obtain ⟨a,p⟩ := (packed_mem V i).mp hi
    have ne : twin i ∉ D := by
      intro hh
      have k := (mem_E _).mp (hd hh)
      rw [twin_bit,a] at k
      simp at k
    rcases p with p|p
    · exact ((mem_both i D).mp (h p)).resolve_right ne
    · have c := ((mem_both _ D).mp (h p)).resolve_left ne
      rwa [twin_twin] at c
  · intro h i hi
    apply (mem_both i D).mpr
    cases b : bit i
    · exact Or.inl (h ((packed_mem V i).mpr ⟨b,Or.inl hi⟩))
    · exact Or.inr (h ((packed_mem V _).mpr
        ⟨by simp [twin_bit,b],Or.inr (by rw [twin_twin]; exact hi)⟩))

/-- Subsets of the even positions of cardinality seven minus the parameter. -/
def omitted (k : ℕ) := Finset.powersetCard (7-k) E

private theorem rem (D : Side) : E \ D ⊆ E :=
  fun _ h => (Finset.mem_sdiff.mp h).1

private theorem omitted_filter (V : Side) (k : ℕ) :
    (omitted k).filter (fun S => V ⊆ both (E \ S)) =
      Finset.powersetCard (7-k) (E \ packed V) := by
  ext S
  rw [Finset.mem_filter,omitted,Finset.mem_powersetCard,Finset.mem_powersetCard,
    covers V _ (rem S)]
  constructor
  · rintro ⟨⟨hs,hk⟩,hv⟩
    refine ⟨?_,hk⟩
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨hs hi,fun hh => (Finset.mem_sdiff.mp (hv hh)).2 hi⟩
  · rintro ⟨hs,hk⟩
    refine ⟨⟨fun _ hi => (Finset.mem_sdiff.mp (hs hi)).1,hk⟩,?_⟩
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨in_E V hi, fun hh => (Finset.mem_sdiff.mp (hs hh)).2 hi⟩

/-- Number of permitted omissions for a mask of the required size. -/
@[expose] def H (k t : ℕ) (V : Side) : ℤ :=
  if V.card = t then (((7-(packed V).card).choose (7-k) : ℕ) : ℤ) else 0

/-- One incidence per pair (V, S) where V has width t and S is
the 7-k unoccupied keys outside a chosen containing k-set. -/
theorem H_incidence (k t : ℕ) (V : Side) :
    H k t V = ∑ S ∈ omitted k,
      if V ∈ Finset.powersetCard t (both (E \ S)) then (1:ℤ) else 0 := by
  unfold H
  by_cases h : V.card = t
  · rw [ite_eq_left h]
    have eq (S : Side) :
        (if V ∈ Finset.powersetCard t (both (E \ S)) then (1:ℤ) else 0) =
          if V ⊆ both (E \ S) then 1 else 0 := by simp [Finset.mem_powersetCard,h]
    simp_rw [eq]
    rw [← Finset.sum_filter,omitted_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
        Finset.card_powersetCard,Finset.card_sdiff_of_subset (in_E V),E_card]
  · simp [Finset.mem_powersetCard,h]

/-- Product counting chosen residue pairs and positions inside them. -/
@[expose] def Htotal (k t : ℕ) : ℤ :=
  ((7 : ℕ).choose k : ℤ) * ((2*k).choose t : ℤ)

theorem H_sum (k t : ℕ) (hk : k ≤ 7) :
    (∑ V : Side, H k t V) = Htotal k t := by
  simp_rw [H_incidence]
  rw [Finset.sum_comm]
  have each (S : Side) (h : S ∈ omitted k) :
      (∑ V : Side, if V ∈ Finset.powersetCard t (both (E \ S))
        then (1:ℤ) else 0) = ((2*k).choose t : ℤ) := by
    obtain ⟨hs,sz⟩ := Finset.mem_powersetCard.mp h
    have card : (E \ S).card = k := by
      rw [Finset.card_sdiff_of_subset hs,E_card,sz]
      omega
    have exactset : Finset.univ.filter (fun V : Side =>
        V ∈ Finset.powersetCard t (both (E \ S))) =
        Finset.powersetCard t (both (E \ S)) := by ext V; simp
    rw [← Finset.sum_filter,exactset,Finset.sum_const,nsmul_eq_mul,mul_one,
        Finset.card_powersetCard,both_card _ (rem S),card]
  calc
    _ = ∑ _S ∈ omitted k, ((2*k).choose t : ℤ) := Finset.sum_congr rfl each
    _ = _ := by
      have sym : (7 : ℕ).choose (7-k) = (7 : ℕ).choose k := by
        interval_cases k <;> norm_num [Nat.choose]
      rw [Finset.sum_const,nsmul_eq_mul,omitted,Finset.card_powersetCard,E_card,sym]
      rfl

/-- The transform is only applied to row sizes 3 through 7.
It is linear in the five incidence counts. -/
@[expose] def aggregate (s : ℕ) (v : ℕ → ℤ) : ℤ :=
  if s=3 then v 2 else
  if s=4 then v 3 - 3*v 2 else
  if s=5 then v 4 - 2*v 3 else
  if s=6 then v 5 - v 4 + v 3 else v 6

private theorem clipped (s p : ℕ) (lo : 3 ≤ s) (hi : s ≤ 7)
    (bound : p ≤ 7) (slots : s ≤ 2*p) :
    ((s-p : ℕ) : ℤ) = aggregate s (fun k => ((7-p).choose (7-k) : ℤ)) := by
  interval_cases s <;> interval_cases p <;>
    first | omega | norm_num [aggregate,Nat.choose]

/-- The bound t ≤ 2p is supplied before using any binomial identity.
This limits p by the true number of occupied even/odd twin fibres. -/
theorem press_formula {s t : ℕ} (lo : 3 ≤ s) (hi : s ≤ 7) (st : s ≤ t)
    (V : Side) :
    press s t V = aggregate s (fun k => H k t V) := by
  unfold press
  by_cases ht : V.card = t
  · obtain ⟨_,a,b⟩ := packed_limits V
    have slots : s ≤ 2*(packed V).card := by omega
    rw [ite_eq_left ht]
    simpa only [H,ite_eq_left ht] using clipped s (packed V).card lo hi b slots
  · simp [H,ht,aggregate]

private theorem linear (s t : ℕ) :
    (∑ V : Side, aggregate s (fun k => H k t V)) =
      aggregate s (fun k => ∑ V : Side, H k t V) := by
  unfold aggregate
  split_ifs <;> simp [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]

theorem pure_formula {s t : ℕ} (lo : 3 ≤ s) (hi : s ≤ 7) (st : s ≤ t) :
    pureWeight s t = aggregate s (fun k => Htotal k t) := by
  unfold pureWeight
  simp_rw [press_formula lo hi st]
  rw [linear]
  unfold aggregate
  simp only [H_sum 2 t (by decide),H_sum 3 t (by decide),H_sum 4 t (by decide),
    H_sum 5 t (by decide),H_sum 6 t (by decide)]

end RF.T41.Fourteen.Rows
