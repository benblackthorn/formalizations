module

public import ConductorDescent.Interval.NineteenDisplay
import ConductorDescent.Interval.StrictTotals
import ConductorDescent.SmallNorm.RatioDirections

/-!
# Longer projected cycles are at the base

A prime at least eleven cannot occur as the only prime above
five at a lag of weight forty. With another projected cycle,
there is no room for two distinct inverse translates of the
longer cycle.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {V : Quartet k A} {W : Quartet k B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ} {D S T U : Finset ℂ}
  {H : Display k A B}

/-- The base subgroup of length q in the common support. -/
@[expose]
noncomputable def axis (D : Finset ℂ) (q : ℕ) : Finset ℂ := D.filter fun z => z ^ q = 1

/-- Pointwise inversion of a set of labels. -/
@[expose]
noncomputable def opposite (T : Finset ℂ) : Finset ℂ := T.image Inv.inv

theorem inverse_mem : z ∈ opposite T ↔ z⁻¹ ∈ T := by
  simp [opposite, inv_eq_iff_eq_inv]

namespace Display

variable (H : Display k A B)

theorem inverse_band (h : Band H.support q T) : Band H.support q (opposite T) := by
  obtain ⟨c,eq⟩ := h.2.2
  refine ⟨?_,?_,c⁻¹,fun z => ?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact H.inverse (h.1 hx)
  · rw [opposite,card_image_of_injective _ inv_injective,h.2.1]
  rw [inverse_mem,eq,inv_pow,inv_eq_iff_eq_inv]

theorem symmetric_axis (h : Band H.support q T) (pos : 0 < q) (same : T = opposite T) :
    T = axis H.support q := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < T.card by rw [h.2.1]; exact pos)
  obtain ⟨c,key⟩ := h.2.2
  have rev := (key _).mp (inverse_mem.mp (same ▸ hz : z ∈ opposite T))
  have main := (key _).mp hz
  rw [inv_pow,main] at rev
  have one : c = 1 := by
    by_contra ne
    have root : c ∈ roots k := main ▸ letter_pow (H.valid (h.1 hz))
    exact (nontrivial_ratio H.pair.odd.pos H.pair.least root ne).diff rev
  rw [one] at key
  exact Subset.antisymm (fun z hz => mem_filter.mpr ⟨h.1 hz, (key _).mp hz⟩)
    (fun z hz => (key _).mpr (mem_filter.mp hz).2)

include H in
theorem other_prime (pack : Packing k (rowBag (correctedList A B t)) L)
    (mem : q ∈ L) (large : 11 ≤ q) : ∃ p ∈ L, 7 ≤ p ∧ p ≠ q := by
  have least := H.pair.least
  by_contra! bad
  have rule (p) (hp : p ∈ L) : p = q ∨ p = 5 ∨ p = 5 := by
    rcases le_or_gt 7 p with yes | small
    · exact .inl (bad p hp yes)
    obtain ⟨pp,pd,_⟩ := pack.part hp
    have low := least.trans_le (Nat.minFac_le_of_dvd pp.two_le pd)
    have := prime_to_sixteen pp low (by omega)
    omega
  obtain ⟨i,j,a,sum,_,pos,_⟩ := totals rule
  have cop := (Nat.coprime_primes (by decide : Nat.Prime 5) (pack.part mem).1).mpr
    (by omega)
  have size := (H.pair.forty pack).sum
  have dv : 5 ∣ q * i := by omega
  have low := Nat.le_of_dvd (pos mem) (cop.dvd_of_dvd_mul_left dv)
  have := Nat.mul_le_mul large low
  omega

theorem base_band (pack : Packing k (rowBag (correctedList A B t)) L)
    (mem : q ∈ L) (large : 11 ≤ q) (b : Band H.support q T) : T = axis H.support q := by
  obtain ⟨p,hp,lo,ne⟩ := H.other_prime pack mem large
  have pp := (pack.part hp).1
  have qp := (pack.part mem).1
  have miss : ¬ p ∣ 5 := fun dv => by
    have := (Nat.prime_dvd_prime_iff_eq pp (by decide)).mp dv
    omega
  obtain ⟨U,small⟩ := pack.band H.pair.hk hp miss (H.supported t)
  exact H.symmetric_axis b qp.pos (b.unique_with (H.inverse_band b) small qp pp ne.symm
    (by have := H.short; omega))

end Display

end ConductorDescent.Interval.Nineteen
