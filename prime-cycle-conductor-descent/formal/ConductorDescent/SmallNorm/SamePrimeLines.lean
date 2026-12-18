module

public import ConductorDescent.SmallNorm.IndexedBlocks
public import ConductorDescent.SmallNorm.RatioDirections
import ConductorDescent.Applications.SeparatedProducts
import ConductorDescent.Interval.PowerImages

/-!
# A cycle receiving two distinct products from one direction needs blocks of its own prime length

Fix a projected ratio and a lag. If the two blocks have different
primes, a given cycle takes at most one product from this direction.
If both have the same prime, distinct products in the cycle require
the cycle to be of that prime length.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k m n r : ℕ} {G : Type u} [Group G] [Fintype G] {A : G → ℂ}
  {p : Fin n → ℕ} {a : Fin n → ℂ} {h z : ℂ}

/-- Possible rth powers of products between two blocks of prime r. -/
@[expose]
noncomputable def lines (m : ℕ) (p : Fin n → ℕ) (a : Fin n → ℂ) (r : ℕ) (h : ℂ) :
    Finset ℂ :=
  ((directions m a h).filter fun e => p e.1 = r ∧ p e.2 = r).image
    (fun e => a e.1 ^ r / a e.2 ^ r)

theorem lines_bound : (lines m p a r h).card ≤ (directions m a h).card :=
  card_image_le.trans (card_filter_le _ _)

theorem lines_empty (nz : ∀ i, a i ≠ 0) (ne : h ≠ 1)
    (unique : ∀ i j, p i = r → p j = r → i = j) : lines m p a r h = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨⟨i, j⟩, he, _⟩ := mem_image.mp hz
  obtain ⟨mem, left, right⟩ := mem_filter.mp he
  have eq : a i ^ m / a j ^ m = h := (mem_filter.mp mem).2
  rw [unique i j left right, div_self (pow_ne_zero _ (nz _))] at eq
  exact ne eq.symm

/-- A row made entirely of r-blocks cannot contribute any products
off its allowed rth powers. -/
@[expose]
noncomputable def allowance (m : ℕ) (p : Fin n → ℕ) (a : Fin n → ℂ) (r : ℕ) (h : ℂ) :
    ℕ := if ∀ i, p i = r then 0 else (directions m a h).card

theorem allowance_le : allowance m p a r h ≤ (directions m a h).card := by
  rw [allowance]
  split <;> omega

/-- Distinct products contributed to the cycle by one row. -/
@[expose]
noncomputable def contributions (A : G → ℂ) (t : G) (r : ℕ) (z : ℂ) : Finset ℂ :=
  let f := fun x => A x * star (A (x * t))
  (univ.filter fun x => f x ∈ cycleBag r z).image f

namespace IndexedBlocks

variable (L : IndexedBlocks m A p a) {t : G}

omit [Fintype G] in
theorem direction (hk : 0 < k) (row : IsRow k A) {x : G}
    (eq : (A x * star (A (x * t))) ^ m = h) :
    (L.site x, L.site (x * t)) ∈ directions m a h := by
  rw [star_eq_inv hk.ne' (row _), ← div_eq_mul_inv, div_pow, L.powered, L.powered] at eq
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, eq⟩

private theorem same_product (hk : 0 < k) (row : IsRow k A) (rp : r.Prime)
    (off : z ^ r ∉ lines m p a r h) {x y : G} {i j : Fin n}
    (hx : L.site x = i) (hy : L.site y = i)
    (hx' : L.site (x * t) = j) (hy' : L.site (y * t) = j)
    (cx : A x * star (A (x * t)) ∈ cycleBag r z)
    (cy : A y * star (A (y * t)) ∈ cycleBag r z)
    (dir : (i, j) ∈ directions m a h) :
    A x * star (A (x * t)) = A y * star (A (y * t)) := by
  classical
  by_cases same : p i = p j
  · have val (w : G) (l : L.site w = i) (s : L.site (w * t) = j) :
        (A w * star (A (w * t))) ^ p i = a i ^ p i / a j ^ p i := by
      rw [star_eq_inv hk.ne' (row _), ← div_eq_mul_inv, div_pow, L.fixed w _ l, same,
        L.fixed _ _ s]
    have e := cycle_power rp cx
    by_cases eq : p i = r
    · subst r
      exact (off (mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨dir, rfl, same.symm⟩,
        (val x hx hx').symm.trans e⟩)).elim
    exact Interval.equal_powers ((Nat.coprime_primes (L.prime i) rp).mpr eq)
      (L.prime i).pos ((val x hx hx').trans (val y hy hy').symm)
      (e.trans (cycle_power rp cy).symm)
  have one := one_crossing (fun x => letter_ne_zero hk.ne' (row x)) (L.prime i) (L.prime j)
    same rp (L.block i) (L.block j) t z
  have eq : (x, x * t) = (y, y * t) := card_le_one.mp one (x, x * t)
    (mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩,
      mem_filter.mpr ⟨mem_univ _, hx'⟩⟩, inv_mul_cancel_left _ _⟩, cx⟩) (y, y * t)
    (mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy⟩,
      mem_filter.mpr ⟨mem_univ _, hy'⟩⟩, inv_mul_cancel_left _ _⟩, cy⟩)
  exact congrArg (directedProduct A) eq

include L in
/-- Each direction supplies at most one distinct value in the cycle
unless the cycle has an allowed rth power. -/
theorem few_contributions (hk : 0 < k) (row : IsRow k A) (rp : r.Prime)
    (dv : r ∣ m) (t : G) (off : z ^ r ∉ lines m p a r (z ^ m)) :
    (contributions A t r z).card ≤ allowance m p a r (z ^ m) := by
  have hit (u) (hu : u ∈ contributions A t r z) :
      ∃ x, A x * star (A (x * t)) ∈ cycleBag r z ∧ A x * star (A (x * t)) = u := by
    obtain ⟨x, hx, eq⟩ := mem_image.mp hu
    exact ⟨x, (mem_filter.mp hx).2, eq⟩
  choose! f mem val using hit
  have dir (u) (hu : u ∈ contributions A t r z) :
      (L.site (f u), L.site (f u * t)) ∈ directions m a (z ^ m) := by
    apply L.direction hk row
    obtain ⟨e, eq⟩ := dv
    have pow := congrArg (fun v : ℂ => v ^ e) (cycle_power rp (mem u hu))
    rwa [← pow_mul, ← pow_mul, ← eq] at pow
  rw [allowance]
  split
  · rename_i all
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    have val (x : G) : A x ^ r = a (L.site x) ^ r := by
      simpa only [all] using L.fixed x _ rfl
    have eq := cycle_power rp (mem u hu)
    rw [star_eq_inv hk.ne' (row _), ← div_eq_mul_inv, div_pow, val, val] at eq
    exact off (mem_image.mpr ⟨(_, _), mem_filter.mpr ⟨dir u hu, all _, all _⟩, eq⟩)
  apply card_le_card_of_injOn (fun u => (L.site (f u), L.site (f u * t))) dir
  intro u hu v hv eq
  obtain ⟨l, s⟩ := Prod.mk.inj eq
  exact (val u hu).symm.trans ((L.same_product hk row rp off l rfl s rfl
    (mem u hu) (mem v hv) (dir v hv)).trans (val v hv))

end IndexedBlocks

end ConductorDescent.SmallNorm
