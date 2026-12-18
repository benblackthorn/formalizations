module

public import ConductorDescent.Boundary.Splitting

/-!
# Choosing disjoint sites for two prime cycles

Work with multisets up to the choice of the two sets of sites.
The two cycles can have coinciding letters. Distinct occurrences
of that letter must still occupy distinct sites.
-/

public section

namespace ConductorDescent

open Boundary

variable {ι : Type*} {W : ι → ℂ} {S : Finset ι} {p q : ℕ} {a b : ℂ}

private theorem pull_occurrences {X : Multiset ℂ} {U : Multiset ι}
    (h : X ≤ U.map W) :
    ∃ T R : Multiset ι, U = T + R ∧ T.map W = X := by
  induction X using Multiset.induction_on generalizing U with
  | empty => exact ⟨0, U, by simp⟩
  | cons z X ih =>
    have hz := Multiset.mem_of_le h (Multiset.mem_cons_self z X)
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
    obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at h
    obtain ⟨T, R, hU, hT⟩ := ih h
    exact ⟨x ::ₘ T, R, by rw [Multiset.cons_add, hU], by rw [Multiset.map_cons, hT]⟩

/-- A set of sites with distinct letters lying in one translate of
the group of p-th roots. -/
structure PrimeBlock (W : ι → ℂ) (p : ℕ) (S : Finset ι) : Prop where
  inj : ∀ x ∈ S, ∀ y ∈ S, W x = W y → x = y
  same : ∀ x ∈ S, ∀ y ∈ S, W x ^ p = W y ^ p

private theorem block_of_cycle (hp : p.Prime) (ha : a ≠ 0)
    (h : S.val.map W = cycleBag p a) :
    PrimeBlock W p S ∧ S.card = p := by
  have hn : (cycleBag p a).Nodup :=
    Multiset.Nodup.map (cycle_entry_injective hp ha) Finset.univ.nodup
  have hu (x : ι) (hx : x ∈ S) : W x ^ p = a ^ p := by
    apply cycle_power hp
    rw [← h]
    exact Multiset.mem_map_of_mem W hx
  have hc := congrArg Multiset.card h
  rw [Multiset.card_map, card_cycleBag] at hc
  refine ⟨⟨?_, fun x hx y hy => (hu x hx).trans (hu y hy).symm⟩, hc⟩
  rw [← h] at hn
  exact (Multiset.nodup_map_iff_inj_on S.nodup).mp hn

/-- Allocate a physical site to each occurrence in two cycles. -/
theorem prime_blocks [Fintype ι] (hp : p.Prime) (hq : q.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : cycleBag p a + cycleBag q b ≤ rowBag W) :
    ∃ S T : Finset ι, Disjoint S T ∧ PrimeBlock W p S ∧ PrimeBlock W q T ∧
      S.card = p ∧ T.card = q := by
  obtain ⟨U, R, hU, he⟩ := pull_occurrences (W := W)
    ((le_self_add : cycleBag p a ≤ _ + cycleBag q b).trans h)
  unfold rowBag at h
  rw [hU, Multiset.map_add, he, Multiset.add_le_add_iff_left] at h
  obtain ⟨V, Z, hV, hf⟩ := pull_occurrences h
  have hn := (Finset.univ : Finset ι).nodup
  rw [hU, hV, ← add_assoc, Multiset.nodup_add, Multiset.nodup_add] at hn
  obtain ⟨⟨h₁, h₂, hd⟩, _⟩ := hn
  obtain ⟨hs, hsc⟩ := block_of_cycle (S := ⟨U, h₁⟩) hp ha he
  obtain ⟨ht, htc⟩ := block_of_cycle (S := ⟨V, h₂⟩) hq hb hf
  exact ⟨_, _, Finset.disjoint_left.mpr (fun _ hx => Multiset.disjoint_left.mp hd hx),
    hs, ht, hsc, htc⟩

end ConductorDescent
