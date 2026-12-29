module

public import Mathlib.NumberTheory.Primorial
public import RFT31ShortDescent

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.ShortRelation

open scoped Classical

variable {ι : Type} {s : Finset ι} {a : ι → ℤ} {z : ι → ℂ} {N M p e : ℕ}

theorem grouped_by_multiple (hs : captures s M)
    (hz : ∀ i ∈ s, IsOfFinOrder (z i)) (hw : weighted s a z = 0) :
    grouped s a z M := by
  let L := ∏ i ∈ s, orderOf (z i)
  have hl : 0 < L := Finset.prod_pos fun i hi => orderOf_pos_iff.mpr (hz i hi)
  have hd (i : ι) (hi : i ∈ s) : z i ^ L = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_prod_of_mem (fun j => orderOf (z j)) hi)
  exact grouped_at_order L a M s z hl hs hd hw

theorem captures_primorial {b : ℕ} (hs : s.card ≤ b) : captures s (primorial b) := by
  intro p hp he
  unfold primorial
  exact Finset.dvd_prod_of_mem (fun k : ℕ => k)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (he.trans hs)), hp⟩)

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.ShortRelation
