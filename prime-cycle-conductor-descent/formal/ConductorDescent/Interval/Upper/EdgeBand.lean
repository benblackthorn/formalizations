module

public import ConductorDescent.Interval.Upper.EdgeSum
public import ConductorDescent.Interval.TimeBands
import ConductorDescent.Further.Range.Singletons

/-!
# A common set of labels for all the larger cycles

The projected label sets of cycles of the same outside prime length
are disjoint or equal. For lengths at least thirteen the support bound
of 25 across all lags rules out two disjoint sets.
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

open Time

variable {S T : Finset ℂ}

theorem support [Group G] (hk : k ≠ 0) (ha : IsRow k A) (hb : IsRow k B)
    (l : Blocks r A) (v : Blocks r B) :
    ∃ S : Finset ℂ, S.card ≤ 25 ∧
      ∀ t : G, ∀ z ∈ rowBag (correctedList A B t), z ^ r ∈ S := by
  let U := univ.image l.label
  let V := univ.image v.label
  have first (x : G) : A x ^ r ∈ U := mem_image.mpr ⟨_, mem_univ _, (l.letters x).symm⟩
  have second (x : G) : B x ^ r ∈ V := mem_image.mpr ⟨_, mem_univ _, (v.letters x).symm⟩
  have four : (univ : Finset (Option (Fin 3))).card = 4 := by simp
  refine ⟨fixed U V, fixed_card (card_image_le.trans four.le) (card_image_le.trans four.le), ?_⟩
  intro t z hz
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
  rcases i with ((_ | x) | (_ | x))
  · change (1 : ℂ) ^ r ∈ fixed U V
    rw [one_pow]
    exact fixed_one
  · exact ordinary hk (ha (x * t)) (first x) (first _) fixed_one left_ratios
  · change (1 : ℂ) ^ r ∈ fixed U V
    rw [one_pow]
    exact fixed_one
  exact ordinary hk (hb (x * t)) (second x) (second _) fixed_one right_ratios

theorem band_of_uniform (hk : k ≠ 0) (qp : q.Prime) (cop : q.Coprime r)
    (cyc : Uniform k q X) (pos : 0 < X.card) (all : ∀ z ∈ X, z ^ r ∈ S) :
    ∃ T, Band S q T := by
  cases cyc with
  | nil => simp at pos
  | cons s a _ _ ha eq _ =>
    subst s
    exact ⟨_, band hk qp cop ha le_self_add all⟩

theorem band_count (hk : k ≠ 0) (qp : q.Prime) (rp : r.Prime) (diff : q ≠ r)
    (cyc : Uniform k q X) (len : X.card = j * q)
    (all : ∀ z ∈ X, z ^ r ∈ S) (few : S.card < 2 * q) (base : Band S q T)
    (hz : z ∈ T) : powerCount r z X = j := by
  induction cyc generalizing j with
  | nil =>
    have : j = 0 := (Nat.mul_eq_zero.mp len.symm).resolve_right qp.ne_zero
    simp [this, powerCount]
  | @cons s a _ _ ha eq Y _ ih =>
    subst s
    have head := band hk qp ((Nat.coprime_primes qp rp).mpr diff) ha le_self_add all
    have hit : z ∈ powerImage r (cycleBag q a) := by rwa [head.unique base few]
    have positive := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hit)
    have one : powerCount r z (cycleBag q a) = 1 :=
      Nat.le_antisymm (powerCount_other hk rp qp diff _ ha) positive
    rw [Multiset.card_add, card_cycleBag] at len
    cases j with
    | zero => have := qp.pos; simp at len; omega
    | succ j =>
      rw [Nat.succ_mul] at len
      rw [powerCount_add, one, ih (j := j) (by omega) (fun v hv =>
        all v (Multiset.mem_add.mpr (.inr hv))), Nat.add_comm]

end ConductorDescent.Interval.Upper
