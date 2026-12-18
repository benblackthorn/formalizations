module

public import ConductorDescent.Interval.Peak.Powers

/-!
# The first lag and the absence of gaps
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

variable {t k a : G}

/-- Every occupied lag except those at the start has an occupied predecessor. -/
@[expose] def First (K H : Finset G) (t k : G) : Prop :=
  k ∈ K ∧ ∀ a, a*k ∈ K → a ∉ H → (t⁻¹*a)*k ∈ K

theorem first_lag (q : Frame p K m H J) (ht : t ∈ near K H.card) (out : t ∉ H) :
    ∃ k, First K H t k := by
  have no : ¬ K ⊆ {t}*K :=
    fun h => out (q.period.close (fun _ hk => ClosedGroup.member.mp (h hk)))
  obtain ⟨k,hk,ne⟩ := not_subset.mp no
  rw [ClosedGroup.member] at ne
  have sub : H*{k} ⊆ K \ ({t}*K) := by
    intro y hy
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hy
    rw [mem_singleton.mp hv]
    refine mem_sdiff.mpr ⟨stable q.period q.left hu hk,?_⟩
    rw [ClosedGroup.member]
    intro r
    apply ne
    have same : t⁻¹*(u*k) = (t⁻¹*u*t)*(t⁻¹*k) := by simp [mul_assoc]
    rw [same] at r
    simpa only [inv_mul_cancel_left] using
      stable q.period q.left (q.left.inv (normalizes q ht out hu)) r
  have e := card_sdiff_add_card_inter K ({t}*K)
  have bound := mem_near.mp ht
  have eq := eq_of_subset_of_card_le sub (by rw [card_mul_singleton];omega)
  refine ⟨k,hk,?_⟩
  intro a ha bad
  by_contra neg
  rw [mul_assoc] at neg
  have r := mem_sdiff.mpr ⟨ha,mt ClosedGroup.member.mp neg⟩
  rw [← eq] at r
  obtain ⟨x,hx,y,hy,l⟩ := mem_mul.mp r
  rw [mem_singleton.mp hy] at l
  exact bad (mul_right_cancel l ▸ hx)

theorem prefix_lags (q : Frame p K m H J) (ht : t ∈ near K H.card)
    (out : t ∉ H) (start : First K H t k) {i : ℕ}
    (hi : (t^i)⁻¹*a ∈ H) (low : ∀ j < i, (t^j)⁻¹*a ∉ H) (ha : a*k ∈ K)
    (s : ℕ) (hs : s ≤ i) : t^s*k ∈ K := by
  have previous (j : ℕ) (l : j ≤ i) : ((t^j)⁻¹*a)*k ∈ K := by
    induction j with
    | zero => simpa using ha
    | succ j ih =>
      rw [pow_succ,mul_inv_rev,mul_assoc t⁻¹]
      exact start.2 _ (ih (by omega)) (low j l)
  have member : (t^s*((t^i)⁻¹*a))*k ∈ K := by
    have v := previous (i-s) (by omega)
    have eq : t^i = t^(i-s)*t^s := by rw [← pow_add,Nat.sub_add_cancel hs]
    rw [eq,mul_inv_rev,← mul_assoc (t^s),← mul_assoc (t^s),mul_inv_cancel,one_mul]
    exact v
  have old := stable q.period q.left (forward q ht out s (q.left.inv hi)) member
  generalize  (t^i)⁻¹*a = v at old
  simpa only [mul_assoc,inv_mul_cancel_left] using old

end Rectangle

end ConductorDescent.Interval.Peak
