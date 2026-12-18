module

public import ConductorDescent.Interval.Upper.SelectedCycles

/-!
# A common bound on the thirteen-cycles away from the axis labels
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

variable [Group G] {t : G} {S T : Finset ℂ}

/-- Every retained horizontal line can take at most one point of each
thirteen-cycle. The other positions must come from mixed directions
or the singletons. -/
theorem off_capacity (b : Bounds k 11 G) (pair : (A, B) ∈ legendrePairs k G)
    (first : w.TwoPrimes) (last : v.TwoPrimes) (a : w.Retains S) (c : v.Retains T)
    (sub : X ≤ rowBag (correctedList A B t)) (cycles : Uniform k 13 X)
    (all : ∀ z ∈ X, z ^ 143 = 1)
    (cost : j + (w.mixedDirections.card + v.mixedDirections.card) + (fixed S T).card ≤ 13) :
    ∃ i, outside 13 (fixed (w.axis 13) (v.axis 13)) X = i * 13 ∧
      i * j ≤ 2 * ((1 - w.e) + (1 - v.e)) := by
  let D := fixed (w.axis 13) (v.axis 13)
  let Y := off D X
  let Z := powerImage 13 Y
  have sel := off_uniform cycles D
  obtain ⟨i, len, _⟩ := multipliers sel
  have subY : Y ≤ X := Multiset.filter_le _ _
  have away : ∀ z ∈ Z, z ∉ D ∧ z ^ 11 = 1 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
    exact ⟨(Multiset.mem_filter.mp hx).2, by
      rw [← pow_mul]; exact all x (Multiset.mem_of_le subY hx)⟩
  have cap := selected_upper b.hk.ne_zero pair first last a c
    (Z := Z) (fun z hz => (away z hz).1) (fun z hz => (away z hz).2) t
  have lines : Z.card ≤ i := by
    have h := power_card (dvd_refl 13) sel
    change Z.card * 13 ≤ _ at h
    omega
  let count := w.mixedDirections.card + v.mixedDirections.card
  have lower := (cover_all b.hk.ne_zero (by decide : Nat.Prime 13) (by decide : ¬ 13 ∣ 11)
    (fixed_one (S := S) (T := T)) (by omega) sel len).1
  have min := Nat.mul_le_mul_left i (show j + count ≤ 13 - (fixed S T).card from
    Nat.le_sub_of_add_le cost)
  have upper := (retained_le (subY.trans sub) (fixed S T)).trans cap
  have lim := Nat.mul_le_mul_left count lines
  rw [mul_add, mul_comm i count] at min
  refine ⟨i, (off_size D X).symm.trans len, ?_⟩
  change i * (13 - (fixed S T).card) ≤ outside 11 (fixed S T) Y at lower
  change _ ≤ count * Z.card + _ + _ at upper
  omega

end ConductorDescent.Interval.Upper
