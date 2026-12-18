module

public import ConductorDescent.Applications.NativeRoster

/-!
# Joining disjoint comparisons

One shared statistic suffices. Complementary rows have equal values
of the statistic, and disjoint ranges give disjoint word sets
on which the desired weight sums can be added.
-/

public section

namespace ConductorDescent.Nineteen

/-- A separated set with a specified weight sum. -/
@[expose]
def Catalog (P : Word → Prop) (f : Word → ℕ) (n : ℕ) : Prop :=
  ∃ S : Finset Word, (∀ u ∈ S, P u) ∧ Separated S ∧ ∑ u ∈ S, f u = n

theorem Catalog.join {P Q R : Word → Prop} {f : Word → ℕ} {n m : ℕ}
    (hp : Catalog P f n) (hq : Catalog Q f m)
    {α : Type*} (key : Word → α) (hk : ∀ {u v}, Paired u v → key u = key v)
    (hd : ∀ u v, P u → Q v → key u ≠ key v)
    (hr : ∀ u, P u → R u) (hs : ∀ u, Q u → R u) : Catalog R f (n+m) := by
  classical
  obtain ⟨S, hS, hsep, hcn⟩ := hp
  obtain ⟨T, hT, htsep, hcm⟩ := hq
  refine ⟨S ∪ T, ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · exact hr u (hS u h)
    exact hs u (hT u h)
  · intro u hu v hv h
    rcases Finset.mem_union.mp hu with hu | hu <;>
      rcases Finset.mem_union.mp hv with hv | hv
    · exact hsep u hu v hv h
    · exact hd _ _ (hS _ hu) (hT _ hv) (hk h)
    · exact hd _ _ (hS _ hv) (hT _ hu) (hk h).symm
    exact htsep u hu v hv h
  have he : Disjoint S T := Finset.disjoint_left.mpr
    fun _ hu hv => hd _ _ (hS _ hu) (hT _ hv) rfl
  rw [Finset.sum_union he, hcn, hcm]

end ConductorDescent.Nineteen
