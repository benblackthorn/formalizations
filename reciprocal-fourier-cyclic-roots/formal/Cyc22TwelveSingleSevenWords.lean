module

public import Cyc22TwelveSingleSevenAdmissible
import Cyc22TwelvePairIndex

/-! The ordinary column uses one bit. A translated column uses an additional bit exactly at its
  nonzero centre. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open DoubleIndex (signed_bit product_sign bit_unique)

/-- Nonzero residue used as a translation offset. -/
abbrev Offset := ↥((Finset.univ : Finset K).erase 0)
/-- Translation offset together with two independent sign bits. -/
abbrev Moved := Offset × Fin 2 × Fin 2

/-- Quadratic character multiplied by a fixed sign. -/
@[expose] noncomputable def plainWord (b : Fin 2) (v : K) : ℂ := bit b * chi v

/-- Translated signed character with a separately chosen value at its zero. -/
@[expose] noncomputable def movedWord (m : Moved) (v : K) : ℂ :=
  if v = -m.1.val then bit m.2.2 else bit m.2.1 * chi (v+m.1.val)

theorem offset_ne (m : Moved) : m.1.val ≠ 0 :=
  (Finset.mem_erase.mp m.1.property).1

theorem plain_good (b : Fin 2) : GoodSign (plainWord b) 0 (bit b) :=
  ⟨signed_bit b, fun v _ _ => by rw [plainWord,add_zero]⟩

theorem moved_good (m : Moved) : GoodSign (movedWord m) m.1.val (bit m.2.1) :=
  ⟨signed_bit _, fun _v _ hv => ite_eq_right hv⟩

theorem plain_polar (b : Fin 2) : Polar (plainWord b) :=
  fun _ hv => product_sign (signed_bit b) (chi_sign hv)

theorem moved_polar (m : Moved) : Polar (movedWord m) := by
  intro v _
  by_cases h : v = -m.1.val
  · rw [movedWord,ite_eq_left h]
    exact signed_bit _
  · rw [movedWord,ite_eq_right h]
    exact product_sign (signed_bit _) (chi_sign (shifted_ne h))

theorem different_words (b : Fin 2) (m : Moved)
    (h : ∀ v : K, v ≠ 0 → plainWord b v = movedWord m v) : False :=
  offset_ne m (distinct_centre (plain_good b) (moved_good m) h).1.symm

theorem moved_unique {m n : Moved} (h : ∀ v : K, v ≠ 0 → movedWord m v = movedWord n v) :
    m = n := by
  obtain ⟨hk,ha⟩ := distinct_centre (moved_good m) (moved_good n) h
  have hd := h (-m.1.val) (neg_ne_zero.mpr (offset_ne m))
  rw [movedWord,ite_eq_left rfl,movedWord,hk,ite_eq_left rfl] at hd
  exact Prod.ext (Subtype.ext hk) (Prod.ext (bit_unique ha) (bit_unique hd))

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
