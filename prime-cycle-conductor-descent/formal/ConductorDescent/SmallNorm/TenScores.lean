module

public import ConductorDescent.SmallNorm.PentadOrbits
public import ConductorDescent.SmallNorm.TenReading
import ConductorDescent.Interval.Realization

/-!
# Crossing and lag scores

Match each word to the occurrences of its row. The crossing test
uses only a partition. The lag test also uses the cyclic orders of
the two sides for the same shift in both rows.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary Finset

universe u

variable {G : Type u} [Fintype G] {s : G → Bool} {r : Fin 126} {t : Fin 10 ≃ G}
  {ξ : ℂ} {W : Word} {A : G → ℂ}

/-- The table gives the weight of every ordered product. -/
@[expose]
def Matches (ξ : ℂ) (A : G → ℂ) (s : G → Bool) (W : Word) (r : Fin 126) (t : Fin 10 ≃ G) :
    Prop :=
  Aligned s r t ∧ ∀ i j, residue (n := modulus) ξ weight (A (t i) * star (A (t j))) =
    edge (W i) (W j)

theorem Fits.matches (fits : Fits ξ W (rowBag A)) (h : IsPrimitiveRoot ξ 105)
    (bound : ∀ i, W i < 210) (half : Halves 5 s) : ∃ r t, Matches ξ A s W r t := by
  obtain ⟨a, z, ha, hz, eq⟩ := fits
  obtain ⟨t, read⟩ := Interval.match_bags eq.symm
  obtain ⟨r, sides⟩ := align half t
  refine ⟨r, t, sides, fun i j => ?_⟩
  rw [read, read]
  exact edge_value h hz ha (bound i) (bound j)

theorem Matches.cross (m : Matches ξ A s W r t) :
    crossing (residue (n := modulus) ξ weight) A s = crossingScore W r := by
  rw [m.1.cross_sum, crossingScore]
  simp only [side, Nat.cast_sum, Nat.cast_add, m.2]

variable [Group G] {g : G}

/-- The contribution at a single site to the two lags. -/
noncomputable def siteScore (ξ : ℂ) (A : G → ℂ) (g x : G) : ZMod modulus :=
  residue ξ weight (A x * star (A (x * g))) +
    (multiplier : ZMod modulus) * residue ξ weight (A x * star (A (x * g ^ 2)))

omit [Fintype G] in
private theorem side_score (m : Matches ξ A s W r t) (ord : orderOf g = 5)
    (v : Bool) (p : Fin 24) (bij : Function.Bijective (order p))
    (read : ∀ i, t (slot r v (order p i)) = t (slot r v 0) * g ^ i.val) :
    ∑ i, siteScore ξ A g (t (slot r v i)) = orbitScore (side W r v) p := by
  let e := Equiv.ofBijective (order p) bij
  rw [← Equiv.sum_comp e, orbitScore, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  have next (j : Fin 5) : t (slot r v (order p (i + j))) =
      t (slot r v (order p i)) * g ^ j.val := by
    rw [read, read i, orbit_add ord, mul_assoc]
  have one : t (slot r v (order p i)) * g = t (slot r v (order p (i + 1))) := by
    rw [next, show (1 : Fin 5).val = 1 by rfl, pow_one]
  have two : t (slot r v (order p i)) * g ^ 2 = t (slot r v (order p (i + 2))) := (next 2).symm
  simp only [e, Equiv.ofBijective_apply, siteScore, one, two, m.2, side, Nat.cast_add, Nat.cast_mul]

theorem Matches.lags (m : Matches ξ A s W r t) (h : Sides s)
    (inside : s g = true) (ne : g ≠ 1) :
    ∃ p q, (t (slot r true 0) * g = t (slot r true 1) → p.val < 6) ∧
      lag (residue (n := modulus) ξ weight) A g +
        (multiplier : ZMod modulus) * lag (residue ξ weight) A (g ^ 2) =
          (cost W r p q : ZMod modulus) := by
  obtain ⟨p, low, pb, ps⟩ := m.1.orders h inside ne true
  obtain ⟨q, _, qb, qs⟩ := m.1.orders h inside ne false
  have ord := h.order inside ne
  refine ⟨p, q, low, ?_⟩
  rw [lag, lag, Finset.mul_sum, ← sum_add_distrib]
  change ∑ x, siteScore ξ A g x = _
  rw [sum_sites t r, side_score m ord true p pb ps, side_score m ord false q qb qs,
    cost, Nat.cast_add]

end ConductorDescent.SmallNorm.Time.Ten
