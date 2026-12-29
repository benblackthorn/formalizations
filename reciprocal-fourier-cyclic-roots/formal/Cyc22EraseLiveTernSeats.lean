module

public import Cyc22EraseLiveTernExact
public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Split (layer)

variable {X : Finset G}

/-- Middle pair consisting of one and its negative modulo eleven. -/
abbrev mid : Finset Key := {1,10}

/-- Extension of a residue set by the two middle positions. -/
abbrev beside (U : Finset Key) := insert 1 (insert 10 U)

/-- Keys paired in either the support or its complement. -/
@[expose] def wheel (X : Finset G) := Split.paired X ∪ Split.paired Xᶜ

theorem apart (X : Finset G) : Disjoint (Split.paired X) (Split.paired Xᶜ) := by
  refine Finset.disjoint_left.mpr ?_
  intro x p r
  simp only [Split.paired, Split.vacant, Finset.mem_inter, bit_compl, Finset.mem_compl] at p r
  exact r.1 p.1

private theorem central_key {x : Split.Key} :
    x ∈ small X true ↔ x ∈ layer X true ∧ x ∈ layer Xᶜ false := by
  simp only [small, Split.paired, Split.vacant, Finset.mem_sdiff, Finset.mem_inter,
      bit_compl, Finset.mem_compl]
  constructor
  · intro h
    exact ⟨h.1, fun h' => h.2 ⟨h',h.1⟩⟩
  · intro h
    exact ⟨h.1, fun h' => h.2 h'.1⟩

theorem central {x : Key} :
    x ∈ small X true ↔ x ∈ layer X true ∧ x ∈ layer Xᶜ false :=
  central_key (x := x)

theorem skip_mid (middle : small X true = mid) {x : Key} (mem : x ∈ mid) :
    x ∉ Split.paired X ∧ x ∉ Split.paired Xᶜ := by
  let k : Split.Key := x
  have mem : k ∈ small X true := by rw [middle]; exact mem
  rw [central_key] at mem
  change k ∉ Split.paired X ∧ k ∉ Split.paired Xᶜ
  simp only [Split.paired, Split.vacant, Finset.mem_inter, bit_compl, Finset.mem_compl] at mem ⊢
  exact ⟨fun h => mem.2 h.1, fun h => h.2 mem.1⟩

theorem partitions (middle : small X true = mid) :
    layer X true = beside (Split.paired X) ∧ layer Xᶜ false = beside (Split.paired Xᶜ) := by
  have step (U : Finset Split.Key) : insert 1 (insert 10 U) = small X true ∪ U := by
    rw [middle]
    change insert 1 (insert 10 U) = ({1,10} : Finset Split.Key) ∪ U
    ext x
    simp
  change layer X true = insert 1 (insert 10 (Split.paired X)) ∧
    layer Xᶜ false = insert 1 (insert 10 (Split.paired Xᶜ))
  rw [step,step]
  constructor
  · ext x
    simp only [small, Split.paired, Split.vacant, Finset.mem_inter, Finset.mem_sdiff,
        Finset.mem_union]
    by_cases y : x ∈ layer X false <;> simp [y]
  · ext x
    rw [Finset.mem_union, central_key]
    simp only [Split.paired, Split.vacant, Finset.mem_inter, bit_compl, Finset.mem_compl]
    by_cases y : x ∈ layer X true <;> simp [y]

theorem as_rows {P R : Three} (middle : small X true = mid)
    (left : Split.paired X = P.keys) (right : Split.paired Xᶜ = R.keys) : Rows X P R := by
  obtain ⟨l,r⟩ := partitions middle
  have a := skip_mid middle (x := 1) (by simp [mid])
  have b := skip_mid middle (x := 10) (by simp [mid])
  rw [left] at l
  rw [right] at r
  rw [left,right] at a b
  exact ⟨left,right,l,r,a.1,b.1,a.2,b.2⟩

theorem wheel_card (cx : X.card = 11) (sz : (Split.paired X).card = 3) : (wheel X).card = 6 := by
  have sum : (∑ _ ∈ wheel X, (1 : ℕ)) =
      (∑ _ ∈ Split.paired X, (1 : ℕ)) + (∑ _ ∈ Split.paired Xᶜ, (1 : ℕ)) := by
    rw [wheel,Finset.sum_union (apart X)]
  simpa [(size_eleven cx).2.1,sz] using sum

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
