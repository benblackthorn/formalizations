module

public import Cyc22ReversePaleyNoTriple

/-! On the diagonal a column with opposite nonzero signs forces the other slots constant. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

variable {E D : Keys} {a b x y : F}

theorem sign_bound (x a : F) : -1 ≤ word x a ∧ word x a ≤ 1 := by
  by_cases hx : x = a
  · rw [word_zero.mpr hx]
    omega
  have h := word_unit hx
  omega

theorem Flat.diagonal_vary (h : Flat E D) (he : E.card = 4) (hd : D.card = 3)
    (ha : a ∈ D) (ha' : a ∈ E) :
    ∃ x ∈ E, ∃ y ∈ E, x ≠ a ∧ y ≠ a ∧ word x a ≠ word y a := by
  by_contra hn
  have hc : (E.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha',he]
  apply no_triple hd hc
  intro x hx y hy
  obtain ⟨hnx,hx'⟩ := Finset.mem_erase.mp hx
  obtain ⟨hny,hy'⟩ := Finset.mem_erase.mp hy
  apply h.same ha hx' ha' hy'
  · rw [word_zero.mpr rfl]
    exact Ne.symm (mt word_zero.mp hnx)
  by_contra hf
  exact hn ⟨x,hx',y,hy',hnx,hny,Ne.symm hf⟩

theorem Flat.diagonal_constant (h : Flat E D) (ha : a ∈ D) (ha' : a ∈ E)
    (hb : b ∈ D) (hab : a ≠ b) (hx : x ∈ E) (hy : y ∈ E) (hxa : x ≠ a)
    (hya : y ≠ a) (hne : word x a ≠ word y a) :
    ∀ e ∈ E, word e b = word a b := by
  have h1 := word_unit hxa
  have h2 := word_unit hya
  have h3 := word_unit hab
  have ho : word y a = -word x a := by omega
  have hf := h a ha' x hx y hy a ha b hb
  unfold area gap at hf
  have hz : word a a = 0 := word_zero.mpr rfl
  rw [hz,sub_zero,sub_zero,ho] at hf
  have he : word x a * (word y b + word x b - 2*word a b) = 0 := by
    linear_combination hf
  have h0 : word x a ≠ 0 := mt word_zero.mp hxa
  have hv := (mul_eq_zero.mp he).resolve_left h0
  have hx' := sign_bound x b
  have hy' := sign_bound y b
  have hxb : word x b = word a b := by omega
  intro e hel
  have hp := h a ha' x hx e hel a ha b hb
  unfold area gap at hp
  rw [hz,sub_zero,sub_zero,hxb,sub_self,mul_zero,sub_zero] at hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left h0)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
