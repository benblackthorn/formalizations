module

public import Cyc22TwelveSingleSevenColumn

/-! The inverse uses the actual parity and residue at each column. No value of a new sign function
  at zero is constrained. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open DoubleIndex (Row by_keys bit_unique)

variable {o : Row} {U V : Shore} {r : RowFrame U}

theorem column_keys (r : RowFrame U) (c : Hole V) (e : Fin 2) (y : K) :
    y ∈ keys V e ↔ y ≠ c.z ∧ stamp r c (r.w * (y-c.z)) = bit e := by
  constructor
  · intro hy
    let j : ↥V := ⟨site e y,mem_keys.mp hy⟩
    have hn := seen_in_hole c j
    have hb := column_stamp r c j
    rw [show j.val = site e y from rfl, residue_site] at hn
    rw [column,show j.val = site e y from rfl,residue_site,parity_site] at hb
    exact ⟨hn,hb⟩
  · rintro ⟨hn,hb⟩
    obtain ⟨j,hj⟩ := column_of_key c hn
    have he := column_stamp r c j
    rw [column,hj,hb] at he
    have ht := key_read j
    rw [hj, ← bit_unique he] at ht
    exact ht

theorem read_column (h : Aligned o r) (c : Hole V) {s : K → ℂ}
    (hs : ∀ v : K, v ≠ 0 → stamp r c v = s v) : colOf o c.z s = V := by
  apply by_keys
  intro e
  ext y
  rw [mem_col, column_keys r c e y, h.scale]
  by_cases hy : y = c.z
  · simp [hy]
  · rw [hs _ (mul_ne_zero (step_ne o.2) (sub_ne_zero.mpr hy))]

theorem read_stamp (h : Aligned o r) {z : K} {s : K → ℂ}
    {c : Hole (colOf o z s)} (hz : c.z = z) (v : K) (hv : v ≠ 0) :
    stamp r c v = s v := by
  obtain ⟨j,hj⟩ := column_full r c hv
  have hb := column_stamp r c j
  rw [hj] at hb
  have hh := ((mem_col o z s _ _).mp (key_read j)).2
  rw [column,h.scale,hz] at hj
  rw [hj] at hh
  exact hb.trans hh.symm

theorem same_hole (c c' : Hole V) : c.z = c'.z := by
  by_contra hn
  exact (c.seen _).mp ((c'.seen _).mpr hn) rfl

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
