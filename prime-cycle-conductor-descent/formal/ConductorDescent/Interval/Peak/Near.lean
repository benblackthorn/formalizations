module

public import ConductorDescent.Interval.Peak.CrossCharge

/-!
# Lags that lose at most one neighbor coset
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Rectangle

open scoped Pointwise

variable {K A B C D H J : Finset G} {m h : ℕ}

variable {t u x z : G}

/-- The lag loses at most h points under left multiplication. -/
@[expose] noncomputable def near (K : Finset G) (h : ℕ) :=
  univ.filter fun t => K.card ≤ (K ∩ ({t}*K)).card+h

theorem mem_near : t ∈ near K h ↔ K.card ≤ (K ∩ ({t}*K)).card+h := by
  simp only [near,mem_filter,mem_univ,true_and]

theorem at_x : x⁻¹*z ∈ near K h ↔
    K.card ≤ (({x}*K) ∩ ({z}*K)).card+h := by
  rw [mem_near,← card_singleton_mul x (K ∩ _),singleton_mul_inter,← mul_assoc,
      singleton_mul_singleton,mul_inv_cancel_left]

theorem nearby_inv : t⁻¹ ∈ near K h ↔ t ∈ near K h := by
  rw [← mul_one t⁻¹,at_x,mem_near]
  change K.card ≤ (({t}*K) ∩ ((1 : Finset G)*K)).card+h ↔ _
  rw [one_mul,inter_comm]

theorem near_symm : (near K h)ᶜ⁻¹ = (near K h)ᶜ := by
  ext t
  rw [mem_inv',mem_compl,mem_compl,nearby_inv]

theorem Frame.shift (q : Frame p K m H J) (hu : u ∈ H) :
    ({u} : Finset G)*K = K := by
  refine eq_of_subset_of_card_le ?_ (by rw [card_singleton_mul])
  intro z hz
  simpa using stable q.period q.left hu (ClosedGroup.member.mp hz)

theorem Frame.unit (q : Frame p K m H J) : H ⊆ near K H.card := by
  intro u hu
  rw [mem_near,q.shift hu,inter_self]
  omega

theorem Frame.right_mul (q : Frame p K m H J) (ht : t ∈ near K H.card) (hu : u ∈ H) :
    t*u ∈ near K H.card := by
  rw [mem_near,← singleton_mul_singleton,mul_assoc,q.shift hu]
  exact mem_near.mp ht

theorem Frame.left_mul (q : Frame p K m H J) (hu : u ∈ H) (ht : t ∈ near K H.card) :
    u*t ∈ near K H.card := by
  rw [← nearby_inv,mul_inv_rev]
  exact q.right_mul (nearby_inv.mpr ht) (q.left.inv hu)

theorem new_move {e f : Edge p G} (a : Short K m H.card A B) (q : Frame p K m H J)
    (j : Joined e f K) : ∃ t ∈ near K H.card, t ∉ H := by
  have eq := two_cosets a q j
  obtain ⟨x,hx⟩ := a.left
  have ne : ¬ A ⊆ {x}*H := by
    intro sub
    have := card_le_card sub
    rw [card_singleton_mul] at this
    have := q.left.positive
    omega
  obtain ⟨z,hz,out⟩ := not_subset.mp ne
  refine ⟨x⁻¹*z,at_x.mpr ?_,mt ClosedGroup.member.mpr out⟩
  have := card_le_card (subset_inter (pillars a.toBox hx) (pillars a.toBox hz))
  have := a.size
  have := q.period.size
  omega

end Rectangle

end ConductorDescent.Interval.Peak
