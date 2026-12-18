module

public import ConductorDescent.Interval.TimePowers
import ConductorDescent.Interval.PowerImages
import ConductorDescent.SmallNorm.OutsideLabels

/-!
# Projected cycles as complete power fibres

A cycle whose length is coprime to the exponent projects
bijectively to a full set of roots of a common nonzero power.
Two such sets of different prime lengths meet at most once.
-/

public section

namespace ConductorDescent.Interval.Time

universe u v

open Boundary Finset
open scoped Classical

variable {k q r m : ℕ} {X : Multiset ℂ} {L : List ℕ} {S T U : Finset ℂ} {a : ℂ}

/-- A complete projected q-cycle in an ambient set of labels. -/
@[expose]
def Band (S : Finset ℂ) (q : ℕ) (T : Finset ℂ) : Prop :=
  T ⊆ S ∧ T.card = q ∧ ∃ c : ℂ, ∀ z : ℂ, z ∈ T ↔ z ^ q = c

theorem band (hk : k ≠ 0) (qp : q.Prime) (cop : q.Coprime m) (ha : a ∈ roots k)
    (sub : cycleBag q a ≤ X) (all : ∀ z ∈ X, z ^ m ∈ S) :
    Band S q (powerImage m (cycleBag q a)) := by
  refine ⟨?_, SmallNorm.labels_exact (Nat.pos_of_ne_zero hk) ha qp cop, (a ^ m) ^ q,
    fun _ => SmallNorm.projected_member (Nat.pos_of_ne_zero hk) ha qp cop⟩
  intro z hz
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
  exact all w (Multiset.mem_of_le sub hw)

theorem Packing.band (h : Packing k X L) (hk : k ≠ 0) (mem : q ∈ L) (miss : ¬ q ∣ m)
    (all : ∀ z ∈ X, z ^ m ∈ S) : ∃ T, Band S q T := by
  obtain ⟨qp, _, a, ha, sub⟩ := h.part mem
  exact ⟨_, Time.band hk qp (qp.coprime_iff_not_dvd.mpr miss) ha sub all⟩

theorem Band.same (u : Band S q T) (v : Band S q U) (meet : T ∩ U ≠ ∅) : T = U := by
  obtain ⟨z, hz⟩ := ne_empty_iff_nonempty.mp meet
  obtain ⟨l, r⟩ := mem_inter.mp hz
  obtain ⟨c, h⟩ := u.2.2
  obtain ⟨d, j⟩ := v.2.2
  have eq := ((h z).mp l).symm.trans ((j z).mp r)
  ext w
  rw [h, j, eq]

theorem Band.meet (u : Band S q T) (v : Band S r U)
    (qp : q.Prime) (rp : r.Prime) (ne : q ≠ r) : (T ∩ U).card ≤ 1 := by
  obtain ⟨c, h⟩ := u.2.2
  obtain ⟨d, j⟩ := v.2.2
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨l, r⟩ := mem_inter.mp hx
  obtain ⟨s, t⟩ := mem_inter.mp hy
  exact equal_powers ((Nat.coprime_primes qp rp).mpr ne) qp.pos
    (((h x).mp l).trans ((h y).mp s).symm) (((j x).mp r).trans ((j y).mp t).symm)

end ConductorDescent.Interval.Time
