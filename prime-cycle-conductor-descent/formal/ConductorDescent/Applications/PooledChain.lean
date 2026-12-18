module

public import ConductorDescent.Applications.PooledAdmissible
public import ConductorDescent.Applications.PooledIndices

/-!
# Reading the common-endpoint test

In a bin with at most two products, a consecutive pair exhausts
the bin. Hence its two outside labels are marked simultaneously,
and either both of them use one slot or neither does.
-/

public section

namespace ConductorDescent.Pooled

open Packed renaming Triple → Edge

variable {u v : Word} {x : List ℕ} {d : Fin 25} {t r i j k : ℕ} {e f : Edge}

private theorem two_members {α : Type} [DecidableEq α] {S : Finset α} {a b : α}
    (hs : S.card ≤ 2) (ha : a ∈ S) (hb : b ∈ S) (hn : a ≠ b) : S = {a, b} := by
  have he : ({a, b} : Finset α).card = 2 := by simp [hn]
  exact (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) (hs.trans he.ge)).symm

private theorem Reading.agree (h : Reading u v x t) (hr : r < 2)
    (hi : i ∈ signed x) (hk : k ∈ signed x) (hm : i = 0 ↔ k = 0)
    (hn : number (row u v r) i = number (row u v r) k) (j : ℕ) :
    (mismatch x (r, i, j) (r, j, k)).testBit t = false := by
  have hm' : (i == 0) = (k == 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact hm
  have hn' : (once x r i).testBit t = (once x r k).testBit t := by
    rw [Bool.eq_iff_iff, h.once_bit hr hi, h.once_bit hr hk, hn]
  simp [mismatch, hm', Nat.testBit_and, Nat.testBit_xor, hn']

private theorem mismatch_active (hm : (mismatch x e f).testBit t = true) :
    (active x e).testBit t = true ∧ (active x f).testBit t = true ∧
      e.1 = f.1 ∧ e.2.2 = f.2.1 := by
  rw [mismatch] at hm
  split at hm
  · next hg =>
    have hc : (active x e &&& active x f).testBit t = true := by
      dsimp only at hm
      split at hm
      · rw [Nat.testBit_and, Bool.and_eq_true] at hm
        exact hm.1
      exact hm
    rw [Nat.testBit_and, Bool.and_eq_true] at hc
    exact ⟨hc.1, hc.2, hg⟩
  simp at hm

private theorem Reading.forced (h : Reading u v x t) (ha : Admissible u v) (hd : d ≠ 0)
    (hr : r < 2) (hi : i ∈ signed x) (hj : j ∈ signed x) (hk : k ∈ signed x)
    (he : merged u v d = {(r, i, j), (r, j, k)}) :
    (mismatch x (r, i, j) (r, j, k)).testBit t = false := by
  have hn := ha.chain r hr d hd ⟨i, h.signed_lt hi⟩ ⟨j, h.signed_lt hj⟩ ⟨k, h.signed_lt hk⟩ he
  exact h.agree hr hi hk hn.1 hn.2 j

private theorem Reading.here (h : Reading u v x t) (he : e ∈ edges x d.val)
    (ha : (Pooled.active x e).testBit t = true) : e ∈ merged u v d := by
  rw [h.merged_eq, List.mem_toFinset, retained, List.mem_filter]
  exact ⟨he, ha⟩

private theorem avoid {M : Finset Edge} (hd : d ≠ 0)
    (hm : ∀ e ∈ edges x d.val, (active x e).testBit t = true → e ∈ M)
    (hc : ∀ r < 2, ∀ i ∈ signed x, ∀ j ∈ signed x, ∀ k ∈ signed x,
      M = {(r, i, j), (r, j, k)} → (mismatch x (r, i, j) (r, j, k)).testBit t = false)
    (hs : M.card ≤ 2) (he : e ∈ edges x d.val) (hf : f ∈ edges x d.val) :
    (mismatch x e f).testBit t ≠ true := by
  intro hn
  obtain ⟨r, i, j⟩ := e
  obtain ⟨s, l, k⟩ := f
  have hp := mismatch_active hn
  obtain rfl : r = s := hp.2.2.1
  obtain rfl : j = l := hp.2.2.2
  obtain ⟨hr, hi, hj, hg⟩ := mem_edges.mp he
  have hk := (mem_edges.mp hf).2.2.1
  have hne : (r, i, j) ≠ (r, j, k) := by
    intro hh
    have : i = j := (Prod.mk.inj (Prod.mk.inj hh).2).1
    have hc : d.val ≠ 0 := fun hz => hd (Fin.ext hz)
    omega
  have hx := two_members hs (hm _ he hp.1) (hm _ hf hp.2.1) hne
  rw [hc r hr i hi j hj k hk hx] at hn
  contradiction

theorem Reading.no_mismatch (h : Reading u v x t) (ha : Admissible u v) (hd : d ≠ 0)
    (hs : (merged u v d).card ≤ 2) (he : e ∈ edges x d.val) (hf : f ∈ edges x d.val) :
    (mismatch x e f).testBit t ≠ true :=
  avoid (M := merged u v d) hd (fun _ => h.here)
    (fun _ hr _ hi _ hj _ hk => h.forced ha hd hr hi hj hk) hs he hf

end ConductorDescent.Pooled
