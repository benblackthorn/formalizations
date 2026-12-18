module

public import ConductorDescent.SmallNorm.Fourteen
import ConductorDescent.SmallNorm.Forty
import ConductorDescent.SmallNorm.OutsideParity
import ConductorDescent.SmallNorm.OutsideResidues
import ConductorDescent.SmallNorm.PuncturePowers
import ConductorDescent.SmallNorm.BlockLabels

/-!
# Prime lengths for the remaining odd inventories

For the two literal companions up to seventeen, reduce the projected
edge counts modulo five. The punctured alternative has even fewer
projected ratios. The same method rules out all lengths above eleven
at nineteen opposite the eleven-block.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k m p q r : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {S : Finset (Fin 7)} {Y : Multiset ℂ}

omit [Group G] in
private theorem first (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (pd : p ∣ m) (qd : q ∣ m) (rd : r ∣ m) (h : Three k p q r (rowBag A)) :
    Nonempty (PowerPartition m A ![p, q, r]) := by
  obtain ⟨_, a, _, Z, ⟨_, _, b, _, c, _, tail⟩, eq⟩ := h
  apply power_partition ![a ^ m, b ^ m, c ^ m]
  rw [eq, tail, Multiset.map_add, Multiset.map_add,
    cycle_repeat pp pd, cycle_repeat qp qd, cycle_repeat rp rd]
  simp [Fin.sum_univ_succ]

omit [Group G] in
private theorem second (qp : q.Prime) (rp : r.Prime) (sd : 7 ∣ m)
    (qd : q ∣ m) (rd : r ∣ m) (three : S.card = 3) (h : Two k q r Y)
    (eq : rowBag B = seventhBag S + Y) : Nonempty (PowerPartition m B ![3, q, r]) := by
  obtain ⟨_, _, a, _, b, _, form⟩ := h
  apply power_partition ![1, a ^ m, b ^ m]
  rw [eq, form, Multiset.map_add, Multiset.map_add, seventh_repeat sd, three,
    cycle_repeat qp qd, cycle_repeat rp rd]
  simp [Fin.sum_univ_succ]

/-- Both literal companions force only fives and sevens. -/
theorem mixed_lengths (ho : Odd k) (least : 5 = k.minFac)
    (size : Fintype.card G = 15 ∨ Fintype.card G = 17)
    (pair : (A, B) ∈ legendrePairs k G)
    (choice : q = 5 ∨ q = 7) (l : Three k 5 5 q (rowBag A))
    (three : S.card = 3) (r : Two k q 7 Y) (eq : rowBag B = seventhBag S + Y)
    (t : G) (ne : t ≠ 1) :
    LengthCycles k (fun i => i = 5 ∨ i = 7) (rowBag (correctedList A B t)) := by
  have odd : Odd (Fintype.card G) := by rcases size with e | e <;> rw [e] <;> decide
  have qp : q.Prime := by rcases choice with rfl | rfl <;> decide
  have qd : q ∣ 35 := by rcases choice with rfl | rfl <;> decide
  obtain ⟨L⟩ := first (by decide) (by decide) qp (by decide) (by decide) qd l
  obtain ⟨R⟩ := second qp (by decide) (by decide) qd (by decide) three r eq
  refine edge_lengths ho least (dvd_refl 35) pair.1 pair.2.1 L R
    (five_lags ho least (by omega) pair) ?_
    (exclude_three ho.pos pair.1 pair.2.1 odd choice L R) t ne
  intro s sp sd bad
  have out : ¬ s ∣ 35 := by
    intro dv
    rcases sp.dvd_mul.mp (show s ∣ 5 * 7 from dv) with h | h
    · exact bad (.inl ((Nat.prime_dvd_prime_iff_eq sp (by decide : Nat.Prime 5)).mp h))
    exact bad (.inr ((Nat.prime_dvd_prime_iff_eq sp (by decide : Nat.Prime 7)).mp h))
  exact ⟨out, high_prime least (dvd_refl 35) sp sd out⟩

/-- Three punctured pentagons give only a single label after projection. -/
theorem punctured_labels (S : Finset (Fin 7)) :
    (powerImage 35 (punctures 5 (seventhBag S))).card ≤ 1 := by
  have legal := punctures_letters (by decide : Nat.Prime 5)
    (seventh_letters (dvd_refl 7) S)
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hx)
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hy)
  exact (legal a ha : a ^ 35 = 1).trans (legal b hb : b ^ 35 = 1).symm

/-- With a punctured companion and three full blocks, nine labels suffice. -/
theorem punctured_lengths (ho : Odd k) (least : 5 = k.minFac)
    (size : Fintype.card G ≤ 19) (pair : (A, B) ∈ legendrePairs k G)
    (choice : q = 5 ∨ q = 7) (l : Three k 5 q 7 (rowBag A))
    {b : ℂ} (eq : rowBag B = punctures 5 (seventhBag S) + cycleBag q b)
    (t : G) (ne : t ≠ 1) :
    LengthCycles k (fun i => i = 5 ∨ i = 7) (rowBag (correctedList A B t)) := by
  have qp : q.Prime := by rcases choice with rfl | rfl <;> decide
  have qd : q ∣ 35 := by rcases choice with rfl | rfl <;> decide
  have left := l.labels (by decide) qp (by decide) (by decide) qd (by decide)
  have right : (powerImage 35 (rowBag B)).card ≤ 2 := by
    rw [eq]
    exact (labels_add _ _ _).trans (Nat.add_le_add (punctured_labels _) (labels_cycle qp qd _))
  exact lengths_35 ho.pos least (five_lags ho least size pair t ne)
    ((lag_labels ho.pos pair.1 pair.2.1 left right t).trans_lt (by decide))

/-- The eleven-block at nineteen excludes all prime lengths above eleven. -/
theorem eleven_lengths (ho : Odd k) (least : 5 = k.minFac)
    (size : Fintype.card G = 19) (pair : (A, B) ∈ legendrePairs k G)
    (l : Three k 5 7 7 (rowBag A))
    (three : S.card = 3) (r : Two k 5 11 Y) (eq : rowBag B = seventhBag S + Y)
    (t : G) (ne : t ≠ 1) :
    LengthCycles k (fun i => i = 5 ∨ i = 7 ∨ i = 11) (rowBag (correctedList A B t)) := by
  have odd : Odd (Fintype.card G) := by rw [size]; decide
  obtain ⟨L⟩ := first (by decide) (by decide) (by decide)
    (by decide : 5 ∣ 385) (by decide) (by decide) l
  obtain ⟨R⟩ := second (by decide) (by decide) (by decide : 7 ∣ 385)
    (by decide) (by decide) three r eq
  refine edge_lengths ho least (by decide : 35 ∣ 385) pair.1 pair.2.1 L R
    (five_lags ho least size.le pair) ?_
    (exclude_thirteen ho.pos pair.1 pair.2.1 odd L R) t ne
  intro s sp sd bad
  have lo := Nat.minFac_le_of_dvd sp.two_le sd
  have big : 13 ≤ s := by
    by_contra! small
    have := prime_to_sixteen sp (by omega) (by omega)
    omega
  refine ⟨?_, big⟩
  intro dv
  rcases sp.dvd_mul.mp (show s ∣ 35 * 11 from dv) with h | h
  · rcases sp.dvd_mul.mp (show s ∣ 5 * 7 from h) with h | h
    · exact (Nat.le_of_dvd (by decide : 0 < 5) h).not_gt (by omega)
    exact (Nat.le_of_dvd (by decide : 0 < 7) h).not_gt (by omega)
  exact (Nat.le_of_dvd (by decide : 0 < 11) h).not_gt (by omega)

end ConductorDescent.SmallNorm
