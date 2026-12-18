module

public import ConductorDescent.SmallNorm.Rectangles
public import ConductorDescent.Interval.LagCounts
import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# The total count at a projected ratio

Sum over all shifts to count every ordered pair of occurrences.
Interchanging the two blocks replaces the ratio by its inverse.
A block of constant power counts every eligible target with the
full multiplicity of the block.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k m p q : ℕ} {X Y : Multiset ℂ} {a b z : ℂ}

/-- Count pairs (x, y) with y^m = x^m / z, including multiplicities. -/
@[expose]
noncomputable def links (m : ℕ) (z : ℂ) (X Y : Multiset ℂ) : ℕ :=
  (X.map fun x => powerCount m (x ^ m / z) Y).sum

theorem links_left (m : ℕ) (z : ℂ) (X Y Z : Multiset ℂ) :
    links m z (X + Y) Z = links m z X Z + links m z Y Z := by
  rw [links, Multiset.map_add, Multiset.sum_add]
  rfl

theorem links_right (m : ℕ) (z : ℂ) (X Y Z : Multiset ℂ) :
    links m z X (Y + Z) = links m z X Y + links m z X Z := by
  simp only [links, powerCount_add, Multiset.sum_map_add]

theorem links_reverse (nz : z ≠ 0) (m : ℕ) (X Y : Multiset ℂ) :
    links m z X Y = links m z⁻¹ Y X := by
  have single (x : ℂ) : links m z {x} Y = links m z⁻¹ Y {x} := by
    induction Y using Multiset.induction_on with
    | empty => simp [links, powerCount]
    | cons y Y ih =>
      rw [← Multiset.singleton_add, links_right, links_left, ih]
      simp only [links, powerCount, Multiset.map_singleton, Multiset.sum_singleton,
        Multiset.count_singleton, div_eq_iff nz, div_inv_eq_mul, eq_comm (a := x ^ m)]
  induction X using Multiset.induction_on with
  | empty => simp [links, powerCount]
  | cons x X ih => rw [← Multiset.singleton_add, links_left, links_right, single, ih]

theorem links_block (part : PartialBlock p a X) (dv : p ∣ m) (z : ℂ) (Y : Multiset ℂ) :
    links m z X Y = X.card * powerCount m (a ^ m / z) Y := by
  have eq : X.map (fun x => powerCount m (x ^ m / z) Y) =
      X.map (fun _ => powerCount m (a ^ m / z) Y) :=
    Multiset.map_congr rfl fun _ hx => by rw [part.powered dv hx]
  rw [links, eq]
  simp [Multiset.map_const']

/-- Two full blocks of the same length do not meet a different ratio. -/
theorem links_empty (pp : p.Prime) (na : a ≠ 0) (nb : b ≠ 0) (nz : z ≠ 0)
    (diff : a ^ p / b ^ p ≠ z) : links p z (cycleBag p a) (cycleBag p b) = 0 := by
  have miss : b ^ p ≠ a ^ p / z := by
    intro eq
    exact diff ((div_eq_iff (pow_ne_zero _ nb)).mpr
      (((div_eq_iff nz).mp eq.symm).trans (mul_comm _ _)))
  rw [links_block (full_block pp na) (dvd_refl p), count_full pp (dvd_refl p),
    ite_eq_right miss, mul_zero]

/-- Mixed rectangles have the same count in both directions at a
ratio whose qth power is one. -/
theorem links_mixed (hk : 0 < k) (pp : p.Prime) (qp : q.Prime) (cop : q.Coprime p)
    (na : a ≠ 0) (hb : b ∈ roots k) (hz : z ∈ roots q) :
    links p z (cycleBag p a) (cycleBag q b) = links p z (cycleBag q b) (cycleBag p a) := by
  have nz := letter_ne_zero qp.ne_zero hz
  rw [links_reverse nz p (cycleBag q b), links_block (full_block pp na) (dvd_refl p),
    links_block (full_block pp na) (dvd_refl p), count_coprime hk hb qp cop,
    count_coprime hk hb qp cop]
  simp only [div_pow, inv_pow, show z ^ q = 1 from hz, inv_one]

theorem links_full (hk : 0 < k) (qp : q.Prime) (cop : q.Coprime m)
    (ha : a ∈ roots k) (hz : z ∈ roots q) :
    links m z (cycleBag q a) (cycleBag q a) = q := by
  unfold links
  have eq : (cycleBag q a).map (fun x => powerCount m (x ^ m / z) (cycleBag q a)) =
      (cycleBag q a).map fun _ => 1 := by
    apply Multiset.map_congr rfl
    intro x hx
    rw [count_coprime hk ha qp cop, div_pow, show z ^ q = 1 from hz, div_one,
      pow_right_comm, cycle_power qp hx, pow_right_comm, ite_eq_left rfl]
  rw [eq]
  simp [Multiset.map_const', card_cycleBag]

variable {G : Type u} [Group G] [Fintype G] {A : G → ℂ}

theorem links_total (hk : 0 < k) (row : IsRow k A) (nz : z ≠ 0) (m : ℕ) :
    ∑ t, powerCount m z (products t A) = links m z (rowBag A) (rowBag A) := by
  have same (x y : G) : (A x * star (A y)) ^ m = z ↔ A y ^ m = A x ^ m / z := by
    rw [star_eq_inv hk.ne' (row y), ← div_eq_mul_inv, div_pow,
      div_eq_iff (pow_ne_zero _ (letter_ne_zero hk.ne' (row y))), eq_comm (a := A y ^ m),
      div_eq_iff nz, mul_comm z]
  simp only [products, powerCount_row, same]
  rw [sum_comm, links, rowBag, Multiset.map_map]
  change _ = ∑ x, powerCount m (A x ^ m / z) (rowBag A)
  apply sum_congr rfl
  intro x _
  rw [powerCount_row]
  exact Equiv.sum_comp (Equiv.mulLeft x) (fun y => if A y ^ m = A x ^ m / z then 1 else 0)

end ConductorDescent.SmallNorm
