module

public import ConductorDescent.Interval.Crossings

/-!
# A single incidence cannot supply a nonzero label difference

One nonempty directed count would already take the entire source to
the entire target. Two source points and one target point then give
a nonidentity period of the full source slot.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

open Finset
open scoped Classical

variable {p : ℕ} {G : Type u} [Group G] {S T : Finset G} {t x : G}

/-- Reversing the lag exchanges the roles of the source and target. -/
theorem cuts_inv (S T : Finset G) (t : G) : cuts T S t⁻¹ = cuts S T t := by
  apply card_bij (fun y _ => y * t⁻¹)
  · intro y hy
    have h := mem_filter.mp hy
    exact mem_filter.mpr ⟨h.2, by simpa using h.1⟩
  · exact fun _ _ _ _ e => mul_right_cancel e
  · intro y hy
    have h := mem_filter.mp hy
    exact ⟨y * t, mem_filter.mpr ⟨h.2, by simpa using h.1⟩, by simp⟩

private theorem all_go (bound : S.card ≤ p)
    (dv : p ∣ cuts S T t) (pos : 0 < cuts S T t) (hx : x ∈ S) : x * t ∈ T := by
  have high := Nat.le_of_dvd pos dv
  have eq : S.filter (fun y => y * t ∈ T) = S :=
    eq_of_subset_of_card_le (filter_subset _ _) (bound.trans high)
  have mem : x ∈ S.filter (fun y => y * t ∈ T) := eq.symm ▸ hx
  exact (mem_filter.mp mem).2

/-- For p ≥ 2 coprime to the group order, two nonempty supports of size
at most p have some lag whose directed count is not divisible by p. -/
theorem single_cuts [Fintype G] (lo : 2 ≤ p) (cop : p.Coprime (Fintype.card G))
    (a : S.card ≤ p) (b : T.card ≤ p) (ns : S.Nonempty) (nt : T.Nonempty)
    (dvd : ∀ t, p ∣ cuts S T t) : False := by
  obtain ⟨x, hx⟩ := ns
  obtain ⟨y, hy⟩ := nt
  have pos {z} (hz : z ∈ S) : 0 < cuts S T (z⁻¹ * y) :=
    card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, by simpa using hy⟩⟩
  have eq := a.antisymm ((Nat.le_of_dvd (pos hx) (dvd _)).trans (card_filter_le _ _))
  obtain ⟨z, hz, ne⟩ := exists_mem_ne (s := S) (by omega) x
  let u := (z⁻¹ * y) * (x⁻¹ * y)⁻¹
  have nu : u ≠ 1 := by
    intro h
    exact ne (inv_injective (mul_right_cancel (mul_inv_eq_one.mp h)))
  have inside (w) (hw : w ∈ S) : w * u ∈ S := by
    have toT := all_go a (dvd _) (pos hz) hw
    have rev := cuts_inv S T (x⁻¹ * y)
    rw [show u = _ from rfl, ← mul_assoc]
    exact all_go b (rev.symm ▸ dvd _) (by rw [rev]; exact pos hx) toT
  obtain ⟨v, hv⟩ := card_pos.mp (cross_pos (S := S) (eq ▸ cop) nu)
  have h := mem_filter.mp hv
  exact mem_compl.mp h.2 (inside v h.1)

end ConductorDescent.Interval
