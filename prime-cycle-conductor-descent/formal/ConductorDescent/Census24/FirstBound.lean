module

public import ConductorDescent.Census24.FirstMatches
public import ConductorDescent.Census24.Descendants

/-!
# The bound from the first three columns

After rotating each row into the chosen orientation, the matching
argument places the pair in a retained three-column node. Undoing
the two rotations costs a factor of nine.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Group → Rectangle

private theorem initial_inclusion {P : Words} {g : List Rectangle}
    (h : Complete 3 initialMenu initialMenu g) (hv : Valid P)
    (ha : Initial P.1) (hb : Initial P.2) :
    P ∈ family 3 (retained 3 initialMenu initialMenu g) := by
  obtain ⟨i,hi,ea,ka⟩ := initial_record hv.1 ha
  obtain ⟨j,hj,eb,kb⟩ := initial_record hv.2.1 hb
  refine h.includes_equal hv hi hj ea eb ?_
  have hp := modulus_pos (by decide : 0 < 3)
  have hn : initialMenu.key j < modulus 3 := kb.trans_lt (Nat.mod_lt _ hp)
  have hm : initialMenu.key i < modulus 3 := ka.trans_lt (Nat.mod_lt _ hp)
  have ho : opposite 3 (initialMenu.key j) < modulus 3 := Nat.mod_lt _ hp
  apply Nat.ModEq.eq_of_lt_of_lt _ hm ho
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [opposite_cast hn, eq_sub_iff_add_eq, ka, kb, ZMod.natCast_mod,
    ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul]
  exact required (by decide : 3 ∣ 24) hv

private theorem initial_bound {g : List Rectangle} (h : Complete 3 initialMenu initialMenu g) :
    solutions.card ≤ 9 * total 3 (retained 3 initialMenu initialMenu g) := by
  refine le_trans ?_ (Nat.mul_le_mul_left 9 (family_le _ _))
  apply translations (n := 3) (r := 1)
  intro P hp
  have hv := mem_solutions.mp hp
  obtain ⟨x,hx,ha⟩ := rotate_thirds hv.1
  obtain ⟨y,hy,hb⟩ := rotate_thirds hv.2.1
  exact ⟨x,hx,y,hy,initial_inclusion h (hv.translate _ _) ha hb⟩

theorem first_bound :
    solutions.card ≤ 9 * total 3 (retained 3 initialMenu initialMenu initialReport.2) :=
  initial_bound first_matches

end ConductorDescent.Census24
