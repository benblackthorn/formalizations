module

public import ConductorDescent.Applications.BandRoot
import Mathlib.Data.Finset.Card

/-!
# The period of a common root

A field endomorphism fixing all coefficients permutes the
common roots. Removing one bounds the period of every
remaining root by the degree of the common divisor minus one.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

open Polynomial

variable {K : Type*} [Field K] {P Q R S : K[X]} {w : ℕ}

omit [Field K] in
private theorem period {f : K → K} (hf : Function.Injective f) {x : K} {S : Finset K}
    (hx : ∀ n : ℕ, f^[n] x ∈ S) : ∃ n : ℕ, 0 < n ∧ n ≤ S.card ∧ f^[n] x = x := by
  have ht : S.card < (Finset.range (S.card + 1)).card := by simp
  have he : Set.MapsTo (fun k : ℕ => f^[k] x) ↑(Finset.range (S.card + 1)) ↑S :=
    fun k _ => hx k
  obtain ⟨i, hi, j, hj, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to ht he
  have step {a b : ℕ} (hb : b ∈ Finset.range (S.card + 1))
      (hl : a < b) (he : f^[a] x = f^[b] x) : ∃ n : ℕ, 0 < n ∧ n ≤ S.card ∧ f^[n] x = x := by
    rw [Finset.mem_range] at hb
    refine ⟨b - a, by omega, by omega, hf.iterate a ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hl.le, he]
  rcases hne.lt_or_gt with h | h
  · exact step hj h heq
  exact step hi h heq.symm

theorem Factor.period {D : K[X]} (h : Factor w P Q R S D) (σ : K →+* K)
    (hp : P.map σ = P) (hq : Q.map σ = Q) {x : K}
    (hx : D.IsRoot x) (hne : x ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ n + 2 ≤ w ∧ σ^[n] x = x := by
  classical
  have hn : D ≠ 0 := by
    intro hd
    have := h.lower
    rw [hd, natDegree_zero] at this
    omega
  let F := D.roots.toFinset
  have hj : 1 ∈ F := Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (dvd_iff_isRoot.mp h.one))
  have hr (n : ℕ) : D.IsRoot (σ^[n] x) := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have lift (U : K[X]) (hu : U.map σ = U) (hd : D ∣ U) :
          X - C (σ (σ^[n] x)) ∣ U := by
        have ht := dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr ih).trans hd)
        rw [dvd_iff_isRoot, IsRoot.def, ← hu, eval_map_apply, IsRoot.def.mp ht, map_zero]
      exact dvd_iff_isRoot.mp (h.greatest _ (lift P hp h.first) (lift Q hq h.second))
  have hm (n : ℕ) : σ^[n] x ∈ F.erase 1 := by
    refine Finset.mem_erase.mpr ⟨?_, Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (hr n))⟩
    intro he
    exact hne (σ.injective.iterate n (he.trans (Function.iterate_fixed (map_one σ) n).symm))
  obtain ⟨n, h₁, h₂, he⟩ := HeightFactors.period σ.injective hm
  rw [Finset.card_erase_of_mem hj] at h₂
  have hu : F.card ≤ D.natDegree := D.roots.toFinset_card_le.trans (card_roots' D)
  have := h.strict
  exact ⟨n, h₁, by omega, he⟩

end ConductorDescent.HeightFactors
