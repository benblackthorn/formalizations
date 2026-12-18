module

public import ConductorDescent.Interval.SignedAccount
public import ConductorDescent.Applications.SeparatedProducts
import ConductorDescent.Interval.PowerImages

/-!
# Counting available directions in a triangle

For a block pair of different lengths the contribution at a given
lag and in a given prime cycle has size at most one. For equal
lengths there is a possible exception, the line of that length.
-/

public section

namespace ConductorDescent.Interval.SignedEven.Layout

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k m r : ℕ} {G : Type u} [Fintype G] {A : G → ℂ}
  {t : G} {z h : ℂ} {i j : Fin 3}

variable (L : Layout k A)

/-- Ordered edges between ordinary blocks with the same specified length. -/
@[expose]
noncomputable def same (m r : ℕ) (h : ℂ) : Finset (Fin 3 × Fin 3) :=
  (directions m L.label h).filter fun e =>
    sizes L.p L.q e.1 = r ∧ sizes L.p L.q e.2 = r

/-- The corresponding possible rth powers of products. -/
@[expose]
noncomputable def rails (m r : ℕ) (h : ℂ) : Finset ℂ :=
  (L.same m r h).image fun e => L.label e.1 ^ r / L.label e.2 ^ r

theorem rails_bound : (L.rails m r h).card ≤ (L.same m r h).card := card_image_le

theorem dir (hk : 0 < k) (dv : 35 ∣ m) {x y : G}
    (hx : L.site x = some i) (hy : L.site y = some j)
    (eq : (A x * star (A y)) ^ m = h) : (i,j) ∈ directions m L.label h := by
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,?_⟩
  obtain ⟨n,rfl⟩ := dv
  rw [star_eq_inv hk.ne' (L.row _),← div_eq_mul_inv,div_pow,pow_mul,pow_mul,
    L.projected hx,L.projected hy,← pow_mul,← pow_mul] at eq
  exact eq

theorem common (hk : 0 < k) {x y : G}
    (hx : L.site x = some i) (hy : L.site y = some j)
    (l : sizes L.p L.q i = r) (u : sizes L.p L.q j = r) :
    (A x * star (A y)) ^ r = L.label i ^ r / L.label j ^ r := by
  have a := L.fixed i x hx
  have b := L.fixed j y hy
  rw [l] at a
  rw [u] at b
  rw [star_eq_inv hk.ne' (L.row _),← div_eq_mul_inv,div_pow,a,b]

variable [Group G]

theorem across (hk : 0 < k) (rp : r.Prime) (diff : sizes L.p L.q i ≠ sizes L.p L.q j)
    {x y : G} (hx : L.site x = some i) (hy : L.site y = some i)
    (ux : L.site (x*t) = some j) (uy : L.site (y*t) = some j)
    (cx : A x * star (A (x*t)) ∈ cycleBag r z)
    (cy : A y * star (A (y*t)) ∈ cycleBag r z) : x = y := by
  have one := one_crossing (fun x => letter_ne_zero hk.ne' (L.row x)) (L.prime i) (L.prime j)
    diff rp (L.distinct i) (L.distinct j) t z
  have eq := card_le_one.mp one (x,x*t)
    (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨L.inside.mpr hx,L.inside.mpr ux⟩,
        inv_mul_cancel_left _ _⟩,cx⟩) (y,y*t)
    (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨L.inside.mpr hy,L.inside.mpr uy⟩,
        inv_mul_cancel_left _ _⟩,cy⟩)
  exact (Prod.mk.inj eq).1

theorem unique (hk : 0 < k) (rp : r.Prime) (miss : ¬(sizes L.p L.q i = r ∧ sizes L.p L.q j = r))
    {x y : G} (hx : L.site x = some i) (hy : L.site y = some i)
    (ux : L.site (x*t) = some j) (uy : L.site (y*t) = some j)
    (cx : A x * star (A (x*t)) ∈ cycleBag r z)
    (cy : A y * star (A (y*t)) ∈ cycleBag r z) :
    A x * star (A (x*t)) = A y * star (A (y*t)) := by
  by_cases eq : sizes L.p L.q i = sizes L.p L.q j
  · have ne : sizes L.p L.q i ≠ r := fun e => miss ⟨e,eq.symm.trans e⟩
    exact equal_powers ((Nat.coprime_primes (L.prime i) rp).mpr ne) (L.prime i).pos
      ((L.common hk hx ux rfl eq.symm).trans (L.common hk hy uy rfl eq.symm).symm)
      ((cycle_power rp cx).trans (cycle_power rp cy).symm)
  rw [L.across hk rp eq hx hy ux uy cx cy]

end ConductorDescent.Interval.SignedEven.Layout
