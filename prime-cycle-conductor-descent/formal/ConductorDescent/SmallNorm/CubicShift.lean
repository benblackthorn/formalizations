module

public import ConductorDescent.SmallNorm.CubicCounts
import ConductorDescent.Boundary.Slices

/-!
# Invariance of projected differences under a third prime

Split a vanishing list in the alphabet supported on 3, q and p.
If p occurs just once, the slices have equal sums and taking
qth powers gives the same cubic differences modulo q in every
slice. Multiplication by a pth root permutes the slices. With
a repeated factor p the slices already vanish separately.
-/

public section

namespace ConductorDescent.SmallNorm.Time

open Finset Boundary ConductorDescent.Interval

variable {k q l : ℕ} {X : Multiset ℂ} {r ζ : ℂ}

private theorem distribute (f : Fin l → Multiset ℂ) (s : Finset (Fin l)) :
    (∑ i ∈ s, f i).map (r * ·) = ∑ i ∈ s, (f i).map (r * ·) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, Multiset.map_add, ih]

private theorem permute [NeZero l] (hp : IsPrimitiveRoot ζ l) (hr : r ∈ roots l)
    (Y : Fin l → Multiset ℂ) (all : ∀ i j, SameCounts q (Y i) (Y j)) :
    let f := fun i : Fin l => (Y i).map (ζ ^ i.val * ·)
    SameCounts q (∑ i, f i) ((∑ i, f i).map (r * ·)) := by
  intro f
  obtain ⟨j, hj, eq⟩ := hp.eq_pow_of_pow_eq_one hr
  let t : Fin l := ⟨j, hj⟩
  rw [distribute, ← Equiv.sum_comp (Equiv.addLeft t) f]
  apply SameCounts.sum
  intro i
  have turn : ζ ^ (t + i).val = r * ζ ^ i.val := by
    rw [Fin.val_add, ← pow_eq_pow_mod _ hp.pow_eq_one, pow_add]
    exact congrArg (· * ζ ^ i.val) eq
  have nz : ζ ^ (t + i).val ≠ 0 := pow_ne_zero _ (hp.ne_zero (NeZero.ne l))
  have move : (f i).map (r * ·) = (Y i).map (ζ ^ (t + i).val * ·) := by
    simp only [f, Multiset.map_map, Function.comp_def, turn, mul_assoc]
  rw [move]
  exact (all _ _).scale nz

theorem shift_counts (rp : l.Prime) (cop : Nat.Coprime 3 q) (cl : Nat.Coprime 3 l)
    (hk : 0 < k) (three : 3 ∣ k) (last : l ∣ k)
    (small : ∀ p : ℕ, p.Prime → p ∣ k → p = 3 ∨ p = q ∨ p = l)
    (legal : AllLetters k X) (zero : X.sum = 0) (hr : r ∈ roots l) :
    SameCounts q X (X.map (r * ·)) := by
  induction k using Nat.strong_induction_on generalizing X with
  | ind k lower =>
    obtain ⟨m, rfl⟩ := last
    have pos : 0 < m := Nat.pos_of_mul_pos_left hk
    have dvd : 3 ∣ m := cl.dvd_of_dvd_mul_left three
    have bound := fun p hp (hd : p ∣ m) => small p hp (dvd_trans hd (Nat.dvd_mul_left _ _))
    let _ : NeZero l := ⟨rp.ne_zero⟩
    by_cases more : l ∣ m
    · obtain ⟨Y, parts, rows, van⟩ := split_repeated rp pos more legal zero
      rw [parts, distribute]
      apply SameCounts.sum
      intro i
      have step := lower m (lt_mul_of_one_lt_left pos rp.one_lt) pos dvd more bound
        (rows i) (van i)
      have nz := pow_ne_zero i.val ((root_primitive (l * m) hk.ne').ne_zero hk.ne')
      simpa only [Multiset.map_map, Function.comp_def, mul_left_comm r] using step.scale nz
    obtain ⟨Y, parts, rows, same⟩ :=
      split_coprime rp pos (rp.coprime_iff_not_dvd.mpr more) legal zero
    have only (p : ℕ) (hp : p.Prime) (hd : p ∣ m) : p = 3 ∨ p = q := by
      rcases bound p hp hd with h | h | rfl
      · exact .inl h
      · exact .inr h
      exact (more hd).elim
    have primitive : IsPrimitiveRoot (root (l * m) ^ m) l :=
      (root_primitive (l * m) hk.ne').pow hk (mul_comm _ _)
    rw [parts]
    exact permute primitive hr Y fun i j => common_counts cop pos dvd only
      (rows i) (rows j) (same i j)

end ConductorDescent.SmallNorm.Time
