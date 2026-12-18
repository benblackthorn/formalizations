module

public import ConductorDescent.SmallNorm.SingleTail
import ConductorDescent.Interval.ListCycles
import ConductorDescent.SmallNorm.Nonzero

/-!
# Vanishing rows with two unequal blocks starting at seven

At order seven plus q the full q-block forces a base cycle. Two would
leave sixteen sites, which cannot be filled. Projection by q gives an
energy excess of q squared, short of the required q times the number
of nonidentity lags.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval

universe u

variable {k q : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {S : Finset (Fin 7)} {Y : Multiset ℂ}

theorem seven_gap (qp : q.Prime) (lo : 7 ≤ q) : q = 7 ∨ 11 ≤ q := by
  have test : ∀ i : Fin 11, 7 ≤ i.val → i.val.Prime → i.val = 7 := by decide
  exact or_iff_not_imp_right.mpr fun h => test ⟨q, by omega⟩ lo qp

private theorem no_sixteen (ho : Odd k) (least : 7 = k.minFac) (cyc : Cycles k Y)
    (len : Y.card = 16) : False := by
  obtain ⟨r, s, rp, sp, lr, rs, h, _⟩ := sorted_two ho least cyc
    (by omega) ⟨8, by omega⟩ (by omega)
  have := seven_gap rp lr
  have := seven_gap sp (by omega)
  omega

/-- The full block of larger size cannot accompany a seven-cycle
in the vanishing row through order 27. -/
theorem exclude_seven_plus (ho : Odd k) (least : 7 = k.minFac) (size : Fintype.card G ≤ 27)
    (pair : (A, B) ∈ legendrePairs k G) (qp : q.Prime) (large : 7 < q)
    (first : Two k 7 q (rowBag A)) (part : SeventhPart S)
    (cyc : Cycles k Y) (eq : rowBag B = seventhBag S + Y) : False := by
  obtain ⟨sd, _, a, ha, b, hb, layout⟩ := first
  have len := congrArg Multiset.card layout
  rw [card_rowBag, Multiset.card_add, card_cycleBag, card_cycleBag] at len
  have other := congrArg Multiset.card eq
  rw [card_rowBag, Multiset.card_add, seventh_card] at other
  have cases := part.size
  have gap := seven_gap qp large.le
  have split (t : G) (ne : t ≠ 1) := Interval.corrected_cycles ho least
    (.inr (.inr ⟨le_rfl, size⟩)) pair ne
  have energy := forced_energy ho.pos pair split qp
    ⟨b ^ q, .inl (by rw [layout, powerCount_add, powerCount_cycle qp]; omega)⟩
    (by rw [← least]; omega)
    (fun Z cz h => no_sixteen ho least cz (by omega))
  have seven : Cycles k (cycleBag 7 a) := by
    simpa only [add_zero] using Cycles.cons 7 a (by decide) sd ha Cycles.nil
  have vanish := retained qp seven (fun Z _ h => by rw [card_cycleBag] at h; omega)
  have vanish' := retained qp cyc (fun Z cz h => no_short_cycles cz (by omega) (by omega))
  have zero : rowSum A = 0 := by
    change (rowBag A).sum = 0
    rw [layout, Multiset.sum_add, cycle_sum (by decide : Nat.Prime 7), cycle_sum qp, add_zero]
  have two := (partner ho.pos pair zero).2
  change (rowBag B).sum * star (rowBag B).sum = 2 at two
  rw [eq, Multiset.sum_add, cycles_zero cyc, add_zero] at two
  have d := projected_seventh qp large.ne' two
  have unit : b ^ q * star (b ^ q) = 1 := by
    rw [star_eq_inv ho.pos.ne' (letter_pow hb), mul_inv_cancel₀
      (pow_ne_zero q (letter_ne_zero ho.pos.ne' hb))]
  dsimp only at energy d
  rw [← row_power, layout, Multiset.map_add, Multiset.sum_add, vanish, zero_add,
    collapse qp, ← row_power B, eq, Multiset.map_add, Multiset.sum_add, vanish', add_zero, d,
    star_mul', star_natCast, mul_mul_mul_comm, unit, mul_one, len,
    Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at energy
  have nz : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr qp.ne_zero
  apply nz
  push_cast at energy
  linear_combination -energy / 6

end ConductorDescent.SmallNorm
