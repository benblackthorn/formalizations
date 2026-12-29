module

public import Cyc22TwelveColumnFrame
public import Cyc22TwelveInversion

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace ColumnFrame
variable {V : Shore} (c : ColumnFrame V)

/-- Scaled residue coordinate of a selected column site. -/
@[expose] def v (w : K) (j : ↥V) : K := c.toKey w (residue j.val)

theorem occupied (j : ↥V) : residue j.val ∈ keys V 0 ∪ keys V 1 := by
  have hk := key_read j
  have he : parity j.val = 0 ∨ parity j.val = 1 := by omega
  rw [Finset.mem_union]
  rcases he with h | h
  · rw [h] at hk
    exact Or.inl hk
  · rw [h] at hk
    exact Or.inr hk

theorem avoids {w : K} (hw : w ≠ 0) (j : ↥V) :
    c.v w j ≠ c.left w ∧ c.v w j ≠ c.right w := by
  have h := (c.full _).mp (occupied j)
  exact ⟨fun he => h.1 (c.to_inj hw he),fun he => h.2 (c.to_inj hw he)⟩

theorem reaches {w : K} (hw : w ≠ 0) {y : K}
    (ha : y ≠ c.left w) (hb : y ≠ c.right w) :
    ∃ j : ↥V, c.v w j = y := by
  have hh : c.fromKey w y ∈ keys V 0 ∪ keys V 1 := by
    apply (c.full _).mpr
    constructor
    · intro he
      exact ha ((c.to_from hw y).symm.trans (congrArg (c.toKey w) he))
    · intro he
      exact hb ((c.to_from hw y).symm.trans (congrArg (c.toKey w) he))
  have hl : ∀ e, c.fromKey w y ∈ keys V e → ∃ j : ↥V, c.v w j = y := by
    intro e he
    refine ⟨⟨site e (c.fromKey w y),mem_keys.mp he⟩,?_⟩
    change c.toKey w (residue (site e (c.fromKey w y))) = y
    rw [residue_site, c.to_from hw]
  exact (Finset.mem_union.mp hh).elim (hl 0) (hl 1)

theorem bias_read {w : K} (hw : w ≠ 0) (j : ↥V) (hn : c.v w j ≠ 0) :
    c.bias w (c.v w j) = bit (parity j.val) := by
  have hk := key_read j
  have he : parity j.val = 0 ∨ parity j.val = 1 := by omega
  unfold bias v
  rw [c.from_to hw]
  rcases he with e | e
  · rw [e] at hk ⊢
    rw [ite_eq_left hk, bit_zero]
  · rw [e] at hk ⊢
    have hu : residue j.val ∉ keys V 0 := by
      intro h
      have hz := Finset.mem_inter.mpr ⟨h,hk⟩
      rw [c.doubled, Finset.mem_singleton] at hz
      exact hn (by simp [v, toKey, hz])
    rw [ite_eq_right hu, bit_one]

theorem zero_at (w : K) (e : Fin 2) (he : c.u ∈ keys V e) :
    ∃ j : ↥V, c.v w j = 0 ∧ parity j.val = e := by
  refine ⟨⟨site e c.u,mem_keys.mp he⟩,?_,parity_site _ _⟩
  change c.toKey w (residue (site e c.u)) = 0
  simp [residue_site, toKey]

theorem both_signs {w : K} (hw : w ≠ 0) (q : C22ProjectiveRoot)
    (f : K → ℂ) (a b : ℂ) :
    (∀ j : ↥V, signal q f (c.v w j) =
      bit (parity j.val) * (a + b * phase q (c.v w j))) ↔
    signal q f 0 = a + b ∧ signal q f 0 = -(a + b) ∧
    ∀ y, y ≠ 0 → y ≠ c.left w → y ≠ c.right w →
      signal q f y = c.bias w y * (a + b * phase q y) := by
  constructor
  · intro he
    obtain ⟨j,hj,ej⟩ := c.zero_at w 0 c.double_mem.1
    obtain ⟨k,hk,ek⟩ := c.zero_at w 1 c.double_mem.2
    refine ⟨by simpa [hj,ej,bit_zero,phase_zero] using he j,
      by simpa [hk,ek,bit_one,phase_zero] using he k, ?_⟩
    intro y hy ha hb
    obtain ⟨i,rfl⟩ := c.reaches hw ha hb
    rw [c.bias_read hw i hy, he i]
  · rintro ⟨hp,hm,he⟩ j
    by_cases hz : c.v w j = 0
    · have h : parity j.val = 0 ∨ parity j.val = 1 := by omega
      rcases h with h | h
      · simpa [hz,h,bit_zero,phase_zero] using hp
      · simpa [hz,h,bit_one,phase_zero] using hm
    · obtain ⟨ha,hb⟩ := c.avoids hw j
      rw [he _ hz ha hb, c.bias_read hw j hz]

end ColumnFrame

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
