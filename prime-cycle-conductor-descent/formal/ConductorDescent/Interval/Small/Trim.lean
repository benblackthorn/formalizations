module

public import ConductorDescent.Interval.StrictCrossings

/-!
# Discarding at most one line from each side of a crossing rectangle
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable {S T U V : Finset G} {t : G}

/-- Against an r-block with `r ≠ q`, at most one site of the q-block contributes
a ratio whose mth power is one for some prime `m ≠ q`. -/
theorem keep_sites (hk : k ≠ 0) (row : IsRow k A)
    (qp : q.Prime) (rp : r.Prime) (ne : q ≠ r) (l : Block A q S) (u : Block A r T) :
    ∃ U ⊆ S, S.card ≤ U.card + 1 ∧
      ∀ x ∈ U, ∀ y ∈ T, ∀ m : ℕ, m.Prime → (A x / A y) ^ m = 1 → m = q := by
  let good (x : G) := ∀ y ∈ T, ∀ m : ℕ, m.Prime → (A x / A y) ^ m = 1 → m = q
  refine ⟨S.filter good, filter_subset _ _, ?_, fun _ hx => (mem_filter.mp hx).2⟩
  have small : (S.filter fun x => ¬ good x).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx v hv
    obtain ⟨sx, nx⟩ := mem_filter.mp hx
    obtain ⟨sv, nv⟩ := mem_filter.mp hv
    unfold good at nx nv
    push Not at nx nv
    obtain ⟨y, ty, i, ip, hy, ni⟩ := nx
    obtain ⟨w, tw, j, jp, hw, nj⟩ := nv
    let m := i * j * r
    have cop : q.Coprime m :=
      (((Nat.coprime_primes qp ip).mpr ni.symm).mul_right
        ((Nat.coprime_primes qp jp).mpr nj.symm)).mul_right ((Nat.coprime_primes qp rp).mpr ne)
    have nz (a : G) := letter_ne_zero hk (row a)
    have hl : A x ^ i = A y ^ i := (div_eq_one_iff_eq (pow_ne_zero _ (nz _))).mp
      ((div_pow _ _ _).symm.trans hy)
    have hr : A v ^ j = A w ^ j := (div_eq_one_iff_eq (pow_ne_zero _ (nz _))).mp
      ((div_pow _ _ _).symm.trans hw)
    have lift {x y : ℂ} {p : ℕ} (h : x ^ p = y ^ p) (dv : p ∣ m) : x ^ m = y ^ m := by
      obtain ⟨d, e⟩ := dv
      rw [e, pow_mul, pow_mul, h]
    have eq : A x ^ m = A v ^ m :=
      (lift hl (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).trans
        ((lift (u.2 _ ty _ tw) (dvd_mul_left _ _)).trans
          (lift hr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).symm)
    apply l.1 sx sv
    apply (div_eq_one_iff_eq (nz _)).mp
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop
      (orderOf_dvd_of_pow_eq_one (by rw [div_pow, l.2 _ sx _ sv, div_self (pow_ne_zero _ (nz _))]))
      (orderOf_dvd_of_pow_eq_one (by rw [div_pow, eq, div_self (pow_ne_zero _ (nz _))])))
  have := card_filter_add_card_filter_not (s := S) good
  omega

theorem free_rectangle (hk : k ≠ 0) (row : IsRow k A)
    (qp : q.Prime) (rp : r.Prime) (ne : q ≠ r) (l : Block A q S) (u : Block A r T) :
    ∃ U ⊆ S, ∃ V ⊆ T, S.card ≤ U.card + 1 ∧ T.card ≤ V.card + 1 ∧
      ∀ x ∈ U, ∀ y ∈ V, ∀ m : ℕ, m.Prime → (A x / A y) ^ m ≠ 1 := by
  obtain ⟨U, sub, size, first⟩ := keep_sites hk row qp rp ne l u
  obtain ⟨V, sb, sz, second⟩ := keep_sites hk row rp qp ne.symm u l
  refine ⟨U, sub, V, sb, size, sz, ?_⟩
  intro x hx y hy m mp eq
  have a := first x hx y (sb hy) m mp eq
  have b := second y hy x (sub hx) m mp (by rw [← inv_div, inv_pow, eq, inv_one])
  exact ne (a.symm.trans b)

end ConductorDescent.Interval.Small
