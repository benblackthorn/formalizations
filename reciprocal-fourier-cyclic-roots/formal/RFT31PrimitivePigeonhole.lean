module

public import RFT31PrimitiveVanishing
import Mathlib.Data.Finset.Card

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

variable {p : ℕ} {R P : Finset (ZMod n)} {r : ZMod n}

/-- There are at most two integers below 2p in a given residue class. -/
theorem no_three_in_two {i j l : ZMod n} (hp : 0 < p)
    (hi : i.val < 2*p) (hj : j.val < 2*p) (hl : l.val < 2*p)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (h1 : i.val % p = j.val % p) (h2 : i.val % p = l.val % p) : False := by
  have hs (a : ℕ) (ha : a < 2*p) : a = a % p ∨ a = a % p + p := by
    have h : a / p < 2 := (Nat.div_lt_iff_lt_mul hp).mpr ha
    have he := Nat.mod_add_div a p
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ h) with hc|hc
    · rw [hc,mul_zero,add_zero] at he
      exact Or.inl he.symm
    · rw [hc,mul_one] at he
      exact Or.inr he.symm
  have h3 (a b : ZMod n) (hh : a ≠ b) : a.val ≠ b.val := by
    intro h
    apply hh
    rw [← ZMod.natCast_zmod_val a,h,ZMod.natCast_zmod_val]
  have h7 := h3 _ _ hij
  have h8 := h3 _ _ hil
  have h9 := h3 _ _ hjl
  have h4 := hs _ hi
  have h5 := hs _ hj
  have h6 := hs _ hl
  omega

theorem no_proper (H : Excursion ω B x v P) (hω : IsPrimitiveRoot ω n)
    (hn : n = n/2*2) (hR : selectors R) (hs : ∀ i ∈ R, i.val < 2*p)
    (ht : (R.filter fun i => v i ≠ 0).card = 3)
    (hp : p.Prime) (hd : p ∣ n) (h3 : ¬p ∣ 3)
    (hr : residue p r = 0) (ho : r.val % 2 = 1) (hnr : r ∉ P)
    (ha : ∀ k ∈ P, k.val % 2 = 1) (hd' : ∀ k ∈ P, residue p k ≠ 0) :
    tones ω v = P := by
  obtain ⟨i,j,l,hij,hil,hjl,he⟩ := Finset.card_eq_three.mp ht
  have hm (a : ZMod n) (hm : a ∈ ({i,j,l} : Finset (ZMod n))) :
      a.val < 2*p ∧ IsOfFinOrder (v a) := by
    rw [← he] at hm
    obtain ⟨hu,hz⟩ := Finset.mem_filter.mp hm
    exact ⟨hs _ hu,(H.entries a).resolve_left hz⟩
  obtain ⟨hi,hu⟩ := hm i (by simp)
  obtain ⟨hj,hv⟩ := hm j (by simp)
  obtain ⟨hl,hw⟩ := hm l (by simp)
  have h := H.anti hω hn ha
  have hz : transform ω v r = 0 := by
    by_contra h'
    exact hnr (H.confined (sounded.mpr h'))
  obtain ⟨e,f⟩ := collapsed_cube hω hn hR h hu hv hw hij hil hjl he ho hz
  refine le_antisymm H.confined ?_
  intro k hk
  apply sounded.mpr
  intro hbad
  obtain ⟨a,b⟩ := collapsed_cube hω hn hR h hu hv hw hij hil hjl he (ha k hk) hbad
  have hne := torsion_ne hu
  exact no_three_in_two hp.pos hi hj hl hij hil hjl
    (twist_same_residue hω hp hd h3 hr (hd' k hk) (twist_cancel hne a e))
    (twist_same_residue hω hp hd h3 hr (hd' k hk) (twist_cancel hne b f))

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
