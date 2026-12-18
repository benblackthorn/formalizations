module

public import ConductorDescent.Applications.PlaneClasses
public import ConductorDescent.Applications.PlaneEdges

/-!
# Indexing both orientations of a class

Sort the positive representatives with 1 first, append their
negatives in the same order and put zero at the beginning.
Every occupied slot has one of the resulting nine labels.
-/

public section

namespace ConductorDescent.Plane

open SharpData

/-- Interpret a label position as a residue. -/
@[expose]
def point (x : ℕ → ℕ) (i : ℕ) : Fin 25 := ⟨x i % 25, Nat.mod_lt _ (by decide)⟩

/-- The numbered signed support of a pattern. -/
structure Labels (u v : Fin 5 → Fin 25) (x : ℕ → ℕ) : Prop where
  bound : ∀ i < 9, x i < 25
  distinct : ∀ i < 9, ∀ j < 9, x i = x j → i = j
  zero : x 0 = 0
  one : x 1 = 1
  opposite : ∀ j < 4, point x (5 + j) = -point x (1 + j)
  positive : ∀ j < 4, point x (1 + j) ∈ classes u v
  covers : ∀ d ∈ support u ∪ support v, ∃ i < 9, point x i = d

private theorem peel {S : Finset (Fin 25)} {n a : ℕ} (hc : S.card = n + 1)
    (hb : ∀ d ∈ S, a < d.val ∧ d.val < 13) :
    ∃ d T, S = insert d T ∧ a < d.val ∧ d.val < 13 ∧ T.card = n ∧
      ∀ i ∈ T, d.val < i.val ∧ i.val < 13 := by
  have hn := Finset.card_pos.mp (by omega : 0 < S.card)
  let d := S.min' hn
  have hd : d ∈ S := S.min'_mem hn
  refine ⟨d, S.erase d, (Finset.insert_erase hd).symm, (hb d hd).1, (hb d hd).2, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem hd, hc, Nat.add_sub_cancel]
  intro i hi
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hi
  exact ⟨lt_of_le_of_ne (S.min'_le i hm) (fun h => hne (Fin.ext h.symm)), (hb _ hm).2⟩

variable {u v : Fin 5 → Fin 25}

private theorem ordered (hp : Pattern u v) :
    ∃ a b c : Fin 25, 1 < a.val ∧ a.val < b.val ∧ b.val < c.val ∧ c.val < 13 ∧
      classes u v = {1, a, b, c} := by
  have h₁ : 1 ∈ classes u v := Finset.mem_filter.mpr ⟨by decide, Or.inl hp.2.2.1⟩
  have hc : ((classes u v).erase 1).card = 3 := by
    rw [Finset.card_erase_of_mem h₁, classes_size hp]
  have hb (d : Fin 25) (hd : d ∈ (classes u v).erase 1) : 1 < d.val ∧ d.val < 13 := by
    obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hd
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
    omega
  obtain ⟨a, T, hT, ha, _, hc, hb⟩ := peel hc hb
  obtain ⟨b, U, rfl, hab, _, hc, hb⟩ := peel hc hb
  obtain ⟨c, V, rfl, hbc, hc, hv, _⟩ := peel hc hb
  refine ⟨a, b, c, ha, hab, hbc, hc, ?_⟩
  rw [← Finset.insert_erase h₁, hT, Finset.card_eq_zero.mp hv, Finset.insert_empty]

private theorem rectangle {a b c : ℕ} (ha : 1 < a) (hab : a < b) (hbc : b < c)
    (hc : c < 13) :
    (∀ i < 9, residue a b c i < 25) ∧
    (∀ i < 9, ∀ j < 9, residue a b c i = residue a b c j → i = j) := by
  constructor
  · intro i hi
    simp only [residue]
    split_ifs <;> omega
  intro i hi j hj he
  simp only [residue] at he
  split_ifs at he <;> omega

variable {x : ℕ → ℕ}

theorem Labels.val (h : Labels u v x) {i : ℕ} (hi : i < 9) :
    (point x i).val = x i := Nat.mod_eq_of_lt (h.bound i hi)

theorem Labels.inj (h : Labels u v x) {i j : ℕ} (hi : i < 9) (hj : j < 9)
    (he : point x i = point x j) : i = j := by
  apply h.distinct _ hi _ hj
  rw [← h.val hi, ← h.val hj, he]

theorem Labels.mark (h : Labels u v x) : point x 0 = 0 := by
  exact Fin.ext ((h.val (i := 0) (by decide)).trans h.zero)

theorem Labels.generator (h : Labels u v x) : point x 1 = 1 := by
  exact Fin.ext ((h.val (i := 1) (by decide)).trans h.one)

private theorem both (a b c : Fin 25) (ha : 1 < a.val) (hab : a.val < b.val)
    (hbc : b.val < c.val) :
    ∀ j < 4, point (residue a.val b.val c.val) (5 + j) =
      -point (residue a.val b.val c.val) (1 + j) := by
  intro j hj
  apply Fin.ext
  rw [Fin.val_neg]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [point, residue, Fin.ext_iff] <;> norm_num <;> split_ifs <;> omega

theorem numbering (hp : Pattern u v) :
    ∃ a b c, 1 < a ∧ a < b ∧ b < c ∧ c < 13 ∧ Labels u v (residue a b c) := by
  obtain ⟨a, b, c, ha, hab, hbc, hc, hs⟩ := ordered hp
  let x := residue a.val b.val c.val
  have hf := both a b c ha hab hbc
  have ht : ∀ d : Fin 25, d ∈ classes u v ↔ ∃ j < 4, point x (1 + j) = d := by
    intro d
    have h₁ : point x 1 = 1 := rfl
    have h₂ : point x 2 = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    have h₃ : point x 3 = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
    have h₄ : point x 4 = c := Fin.ext (Nat.mod_eq_of_lt c.isLt)
    rw [hs]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide, h₁⟩
      · exact ⟨1, by decide, h₂⟩
      · exact ⟨2, by decide, h₃⟩
      exact ⟨3, by decide, h₄⟩
    rintro ⟨j, hj, rfl⟩
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [h₁, h₂, h₃, h₄]
  have hr := rectangle ha hab hbc hc
  refine ⟨_, _, _, ha, hab, hbc, hc, hr.1, hr.2, rfl, rfl, hf,
    fun j hj => (ht _).mpr ⟨j, hj, rfl⟩, ?_⟩
  intro d hd
  by_cases hz : d = 0
  · exact ⟨0, by decide, hz.symm⟩
  have hh : ∀ d : Fin 25, d ≠ 0 → d ∈ half ∨ -d ∈ half := by decide
  rcases hh d hz with h | h
  · obtain ⟨j, hj, he⟩ := (ht _).mp (Finset.mem_filter.mpr ⟨h, Or.inl hd⟩)
    exact ⟨1 + j, by omega, he⟩
  obtain ⟨j, hj, he⟩ := (ht _).mp (Finset.mem_filter.mpr ⟨h, Or.inr (by rwa [neg_neg])⟩)
  exact ⟨5 + j, by omega, (hf _ hj).trans ((congrArg Neg.neg he).trans (neg_neg d))⟩

end ConductorDescent.Plane
