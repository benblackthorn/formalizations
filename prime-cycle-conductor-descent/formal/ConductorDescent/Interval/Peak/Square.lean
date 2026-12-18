module

public import ConductorDescent.Interval.SingleCuts
import ConductorDescent.Interval.GramCases

/-!
# Divisibility at every lag excludes a pooled count of 2p between full slots
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Full

/-- One full slot from each of the two transitions. -/
structure Side (p : ℕ) (G : Type u) where
  /-- The p sites at the chosen endpoint of the first transition. -/
  a : Finset G
  /-- The p sites at the chosen endpoint of the second transition. -/
  b : Finset G
  first : a.card = p
  second : b.card = p

namespace Side

variable (X Y : Side p G)

/-- Total number of transitions at a right lag. -/
@[expose]
noncomputable def entry (t : G) : ℕ := cuts X.a Y.a t + cuts X.b Y.b t

omit [Fintype G] in
theorem inv (t : G) : Y.entry X t⁻¹ = X.entry Y t := by
  rw [entry,entry,cuts_inv,cuts_inv]

omit [Fintype G] in
theorem bound (t : G) : X.entry Y t ≤ 2*p := by
  have h : cuts X.a Y.a t ≤ X.a.card := card_filter_le _ _
  have g : cuts X.b Y.b t ≤ X.b.card := card_filter_le _ _
  rw [X.first] at h
  rw [X.second] at g
  unfold entry
  omega

theorem diag : X.entry X 1 = 2*p := by
  have f := cross_add_overlap X.a 1
  have g := cross_add_overlap X.b 1
  rw [cross_one,X.first] at f
  rw [cross_one,X.second] at g
  unfold entry
  omega

theorem total : ∑ t, X.entry Y t = 2*p*p := by
  unfold entry
  rw [sum_add_distrib,cuts_sum,cuts_sum,X.first,X.second,Y.first,Y.second]
  ring

end Side

variable {X Y : Side p G} {S T : Finset G}

omit [Fintype G] in
private theorem all_mem {t : G} (all : cuts S T t = S.card) {x : G} (hx : x ∈ S) :
    x*t ∈ T := by
  have eq : S.filter (fun y => y*t ∈ T) = S :=
    eq_of_subset_of_card_le (filter_subset _ _) all.ge
  have h : x ∈ S.filter (fun y => y*t ∈ T) := eq.symm ▸ hx
  exact (mem_filter.mp h).2

omit [Fintype G] in
private theorem move {t : G} (a : S.card = p) (b : T.card = p)
    (full : cuts S T t = p) (g : G) : cuts S T (g*t) = cuts S S g := by
  have rev := cuts_inv S T t
  apply congrArg Finset.card
  ext x
  rw [mem_filter,mem_filter,← mul_assoc]
  constructor
  · intro h
    have z := all_mem (rev.trans (full.trans b.symm)) h.2
    exact ⟨h.1,by simpa using z⟩
  exact fun h => ⟨h.1,all_mem (full.trans a.symm) h.2⟩

theorem no_double (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (dv : ∀ g, p ∣ X.entry Y g) (t : G) : X.entry Y t ≠ 2*p := by
  intro high
  have f : cuts X.a Y.a t ≤ p := (card_filter_le _ _).trans_eq X.first
  have g : cuts X.b Y.b t ≤ p := (card_filter_le _ _).trans_eq X.second
  unfold Side.entry at high
  apply Gram.no_symmetric (by omega) (.inr ⟨by omega,n⟩) X.first X.second
  intro u
  have h := dv (u*t)
  rw [Side.entry,move X.first Y.first (t := t) (by omega),
    move X.second Y.second (t := t) (by omega)] at h
  have id : cross X.a u + cross X.b u + (cuts X.a X.a u + cuts X.b X.b u) = 2*p := by
    have l := cross_add_overlap X.a u
    have r := cross_add_overlap X.b u
    rw [X.first] at l
    rw [X.second] at r
    omega
  exact (Nat.dvd_add_left h).mp (id.symm ▸ dvd_mul_left _ _)

/-- Indicator matrix after division by p. -/
structure Binary (X Y : Side p G) (K : Finset G) : Prop where
  mass : K.card = 2*p
  value : ∀ t, X.entry Y t = if t ∈ K then p else 0

theorem binary (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (dv : ∀ t, p ∣ X.entry Y t) : ∃ K, Binary X Y K := by
  let K := univ.filter fun t => X.entry Y t ≠ 0
  have step (t : G) : X.entry Y t = if t ∈ K then p else 0 := by
    have nd := no_double lo n dv t
    have bd := X.bound Y t
    have mem : t ∈ K ↔ X.entry Y t ≠ 0 := by simp [K]
    by_cases h : t ∈ K
    · rw [ite_eq_left h]
      have nz := mem.mp h
      obtain ⟨a,eq⟩ := dv t
      have lt : a < 2 := by
        by_contra! ge
        have := Nat.mul_le_mul_left p ge
        omega
      interval_cases a <;> simp at eq <;> omega
    rw [ite_eq_right h]
    exact by_contra (fun e => h (mem.mpr e))
  refine ⟨K,?_,step⟩
  have eq := sum_congr (s₁ := univ) rfl (fun t _ => step t)
  rw [X.total Y,← sum_filter] at eq
  simp only [sum_const,filter_mem_eq_inter,univ_inter,nsmul_eq_mul,Nat.cast_id] at eq
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) eq.symm

end Full

end ConductorDescent.Interval.Peak
