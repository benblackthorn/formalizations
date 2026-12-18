module

public import ConductorDescent.Interval.Small.SeptetLags
public import ConductorDescent.Interval.Small.MovingPower
import ConductorDescent.SmallNorm.PowerMultiplicity
import ConductorDescent.SmallNorm.BlockLabels
import ConductorDescent.Interval.AssemblyBags

/-!
# One power for the two rows
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}

/-- A common power whose entries are qth roots. In the repeated
case at least one powered entry differs from one. -/
@[expose]
def Layer (q m : ℕ) (A B : G → ℂ) : Prop :=
  3 ∣ m ∧ (∀ x, (A x ^ m) ^ q = 1) ∧ (∀ x, (B x ^ m) ^ q = 1) ∧
    (q ∣ m → ¬ ((∀ x, A x ^ m = 1) ∧ (∀ x, B x ^ m = 1)))

theorem choose (hk : 0 < k) (l : IsRow k A) (r : IsRow k B)
    (qp : q.Prime) (pos : 0 < p) (td : 3 ∣ p) (cop : Nat.Coprime p q) :
    ∃ m, p ∣ m ∧ Layer q m A B := by
  let W := Sum.elim A B
  have legal : IsRow k W := by
    rintro (x | y)
    · exact l x
    exact r y
  obtain ⟨m, dv, bound, moves⟩ := SingleShift.pick hk legal qp pos cop
  refine ⟨m, dv, td.trans dv, fun x => bound (.inl x), fun x => bound (.inr x), ?_⟩
  rintro qm ⟨a,b⟩
  have h := moves qm
  have all (x) : W x ^ m = 1 := by cases x with
    | inl x => exact a x
    | inr y => exact b y
  rw [power_sites] at h
  simp [all] at h

theorem Row.small (h : Row k A) (td : 3 ∣ m) (fd : 5 ∣ m) :
    (powerImage m (rowBag A)).card ≤ 3 ∧ 0 < powerCount m 1 (rowBag A) := by
  have shape : ∃ X, Adjusted A X ∧ (Two k 3 3 X ∨ Two k 3 5 X) := by
    rcases h with d | d
    · obtain ⟨X, adj, u⟩ := d.form
      exact ⟨X, adj, .inl u⟩
    obtain ⟨X, adj, u⟩ := d.form
    exact ⟨X, adj, .inr u⟩
  obtain ⟨X, adj, u⟩ := shape
  have small : (powerImage m X).card ≤ 2 :=
    u.elim (fun x => x.labels (by decide) (by decide) td td)
      (fun x => x.labels (by decide) (by decide) td fd)
  rcases adj with ⟨_, rfl⟩ | ⟨_, eq⟩
  · rw [Assembly.completed] at small u
    refine ⟨(card_le_card (labels_mono m (Multiset.le_cons_self _ _))).trans
      (small.trans (by decide : 2 ≤ 3)), ?_⟩
    have step : powerCount m 1 (1 ::ₘ rowBag A) = 1 + powerCount m 1 (rowBag A) := by
      simp [powerCount, add_comm]
    rcases u with ⟨_, _, a, _, b, _, e⟩ | ⟨_, _, a, _, b, _, e⟩
    · rw [e, powerCount_add, count_full (by decide) td, count_full (by decide) td] at step
      split_ifs at step <;> omega
    rw [e, powerCount_add, count_full (by decide) td, count_full (by decide) fd] at step
    split_ifs at step <;> omega
  rw [eq]
  refine ⟨(labels_add m _ _).trans ?_, ?_⟩
  · simpa [powerImage] using (Nat.add_le_add_left small 1)
  rw [powerCount_add]
  simp [powerCount]

end ConductorDescent.Interval.Small.Septet
