module

public import Cyc22ReversePaleySilent

/-! A live anchored weight cannot be cut down to one rational direction. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {k : F} {E D : Keys} {w : Signal}

theorem SignedWord.not_proportional (h : SignedWord q k E D w) (hk : k ≠ 0)
    {u : F} {d : ℤ} (hd : d ≠ 0)
    (hp : ∀ x : F, ∃ a : ℤ, (d : ℂ)*w x = w u * (a : ℂ)) : False := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  let f := fun x => Classical.choose (hp x)
  have hf (x : F) : (d : ℂ)*w x = w u * (f x : ℂ) := Classical.choose_spec (hp x)
  have hl : ∀ e : F, (d : ℂ)*w e = 0 → w e = 0 :=
    fun _ hu => (mul_eq_zero.mp hu).resolve_left hd'
  have hu : w u ≠ 0 := by
    intro h0
    apply h.live
    funext e
    exact hl e (by rw [hf,h0,zero_mul])
  have he (g : Signal) (hg : price w g = 0) :
      price (fun e => (f e : ℂ)) g = 0 := by
    apply mul_left_cancel₀ hu
    rw [mul_zero,← mul_zero (d : ℂ),← hg]
    simp only [price,Finset.mul_sum,← mul_assoc,hf]
  have h0 := anchored_cancel q hk f (he _ h.mass) (he _ h.hole)
  apply h.live
  funext e
  exact hl e (by rw [hf,h0,Pi.zero_apply,Int.cast_zero,mul_zero])

theorem SignedWord.no_grid (h : SignedWord q k E D w) (hk : k ≠ 0)
    {u : F} {d : ℤ} (hd : d ≠ 0)
    (test : ∀ x ∈ E, x ≠ u → ∃ f : F → ℤ, Silent w f ∧
      ∀ e ∈ E, e ≠ u → f e = if e=x then d else 0) : False := by
  apply h.not_proportional (u := u) hk hd
  intro x
  by_cases hx : x = u
  · subst x
    exact ⟨d,mul_comm _ _⟩
  by_cases hc : x ∈ E
  · obtain ⟨f,hf,hs⟩ := test x hc hx
    exact ⟨-f u,hf.spike h.support hx hs⟩
  have hz : w x = 0 := by
    by_contra ha
    exact hc (h.support x ha)
  exact ⟨0,by simp [hz]⟩

theorem last_member {T E : Keys} (ht : T ⊆ E) (hd : T.card + 1 = E.card) :
    ∃ u ∈ E, u ∉ T ∧ ∀ x ∈ E, x ≠ u → x ∈ T := by
  have hh : ∃ u ∈ E, u ∉ T := by
    by_contra hn
    have hle := Finset.card_le_card (show E ⊆ T from fun x hx =>
      Classical.byContradiction fun h => hn ⟨x,hx,h⟩)
    omega
  obtain ⟨u,hu,hb⟩ := hh
  have he : insert u T = E := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hj
      · exact hu
      exact ht hj
    rw [Finset.card_insert_of_notMem hb,hd]
  refine ⟨u,hu,hb,?_⟩
  intro x hx hxu
  rw [← he,Finset.mem_insert] at hx
  exact hx.resolve_left hxu

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
