module

public import RFT31GraphFourier
public import Mathlib.RingTheory.RootsOfUnity.Minpoly

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open Polynomial

/-- A common integral polynomial for the source and its indicated conjugate. -/
@[expose] def follows (N a : ℕ) (x y : ℂ) : Prop :=
  ∀ ξ : ℂ, IsPrimitiveRoot ξ N → ∃ P : ℤ[X], aeval ξ P = x ∧ aeval (ξ ^ a) P = y

variable {N a : ℕ} {x y : ℂ}

theorem follow_root [NeZero N] (hx : x ^ N = 1) (a : ℕ) : follows N a x (x^a) := by
  intro ξ hξ
  obtain ⟨b, _, hb⟩ := hξ.eq_pow_of_pow_eq_one hx
  refine ⟨X^b, ?_, ?_⟩
  · rw [map_pow, aeval_X, hb]
  · rw [map_pow, aeval_X, CongruenceTorus.pow_flip ξ a b, hb]

theorem follow_sum {ι : Type} (s : Finset ι) (f g : ι → ℂ)
    (h : ∀ i ∈ s, follows N a (f i) (g i)) :
    follows N a (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  intro ξ hξ
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨P, hp, hp'⟩ := h i (Finset.mem_insert_self i s) ξ hξ
    obtain ⟨Q, hq, hq'⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨P+Q, ?_, ?_⟩
    · rw [map_add, hp, hq, Finset.sum_insert hi]
    · rw [map_add, hp', hq', Finset.sum_insert hi]

theorem follow_value (hn : 0 < N) (ha : a.Coprime N) (h : follows N a x y)
    {b : ℕ} (hx : x = b) : y = b := by
  let : NeZero N := ⟨hn.ne'⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℂ, IsPrimitiveRoot ξ N :=
    ⟨_, Complex.isPrimitiveRoot_exp N hn.ne'⟩
  obtain ⟨P, hp, hq⟩ := h ξ hξ
  have hz : aeval ξ (P - (b : ℤ[X])) = 0 := by rw [map_sub, hp, map_natCast, hx, sub_self]
  obtain ⟨Q, hd⟩ := minpoly.isIntegrallyClosed_dvd (hξ.isIntegral hn) hz
  have he : aeval (ξ ^ a) (P - (b : ℤ[X])) = 0 := by
    rw [hd, map_mul, hξ.minpoly_eq_pow_coprime ha, minpoly.aeval, zero_mul]
  rw [map_sub, hq, map_natCast] at he
  exact sub_eq_zero.mp he

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
