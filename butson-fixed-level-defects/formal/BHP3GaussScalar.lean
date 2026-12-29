module

public import BHP3CharacterCarrier


public section

/- Character calculations over a domain with χ(1) ≠ 1.
No choice of complex or residual root. -/
namespace BHP3Rect.Gauss

variable {K : Type*} [CommRing K]

/-- Translation of the summation variable by a residue. -/
def shift (a : F) : F ≃ F where
  toFun s := s + a
  invFun s := s - a
  left_inv s := add_sub_cancel_right s a
  right_inv s := sub_add_cancel s a

theorem phase_zero [IsDomain K] (χ : Phase K) (hn : χ.val 1 ≠ 1) :
    (∑ s : F, χ.val s) = 0 := by
  have hp := Equiv.sum_comp (shift 1) χ.val
  change (∑ s : F, χ.val (s+1)) = ∑ s : F, χ.val s at hp
  simp only [χ.add, ← Finset.sum_mul] at hp
  have h : (∑ s : F, χ.val s) * (χ.val 1 - 1) = 0 := by
    rw [mul_sub, mul_one, hp, sub_self]
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hn)

private theorem sum5 (f : F → K) :
    (∑ s : F, f s) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have h5set : (Finset.univ : Finset F) = {0,1,2,3,4} := by decide
  rw [h5set, Finset.sum_insert (by decide : (0 : F) ∉ ({1,2,3,4} : Finset F)),
    Finset.sum_insert (by decide : (1 : F) ∉ ({2,3,4} : Finset F)),
    Finset.sum_insert (by decide : (2 : F) ∉ ({3,4} : Finset F)),
    Finset.sum_insert (by decide : (3 : F) ∉ ({4} : Finset F)),
    Finset.sum_singleton]
  ring1

/-- One-variable quadratic Gauss sum over the five residues. -/
@[expose] def G (χ : Phase K) (u : F) : K := ∑ s : F, χ.val (u*s^2)

private theorem shape (χ : Phase K) (u : F) :
    G χ u = 1 + 2*χ.val u + 2*χ.val (-u) := by
  have hm : u * (-1) = -u := by rw [mul_neg, mul_one]
  unfold G
  rw [sum5, show (0 : F)^2 = 0 by decide, show (1 : F)^2 = 1 by decide,
    show (2 : F)^2 = -1 by decide, show (3 : F)^2 = -1 by decide,
    show (4 : F)^2 = 1 by decide, mul_zero, χ.zero, mul_one, hm]
  ring1

private theorem orbit_sum [IsDomain K] (χ : Phase K) (hn : χ.val 1 ≠ 1)
    {u v : F} (hu : u*v = 1) :
    1 + χ.val u + χ.val (-u) + χ.val (2*u) + χ.val (-(2*u)) = 0 := by
  let e : F ≃ F :=
    { toFun := fun s => s*u
      invFun := fun s => s*v
      left_inv := fun s => by change s*u*v = s; rw [mul_assoc, hu, mul_one]
      right_inv := fun s => by
        change s*v*u = s
        rw [mul_assoc, mul_comm v u, hu, mul_one] }
  have h := (Equiv.sum_comp e χ.val).trans (phase_zero χ hn)
  change (∑ s : F, χ.val (s*u)) = 0 at h
  rw [sum5, zero_mul, χ.zero, one_mul, show (3 : F) = -2 by decide,
    show (4 : F) = -1 by decide, neg_mul, neg_mul, one_mul] at h
  linear_combination h

theorem square_product [IsDomain K] (χ : Phase K) (hn : χ.val 1 ≠ 1)
    {u v : F} (hu : u*v = 1) : G χ u * G χ u = 5 := by
  have hp : χ.val u * χ.val u = χ.val (2*u) := by rw [two_mul, χ.add]
  have hm : χ.val (-u) * χ.val (-u) = χ.val (-(2*u)) := by
    rw [show -(2*u) = -u + -u by ring1, χ.add]
  have ho : χ.val u * χ.val (-u) = 1 := by rw [← χ.add, add_neg_cancel, χ.zero]
  have hw := orbit_sum χ hn hu
  rw [shape]
  linear_combination 4 * hw + 4 * hp + 8 * ho + 4 * hm

theorem twist_product [IsDomain K] (χ : Phase K) (hn : χ.val 1 ≠ 1)
    {u v : F} (hu : u*v = 1) : G χ u * G χ (u*2) = -5 := by
  have hw := orbit_sum χ hn hu
  have hg : G χ (u*2) = -G χ u := by
    rw [shape, shape, mul_comm u (2 : F)]
    linear_combination 2 * hw
  rw [hg, mul_neg, square_product χ hn hu]

/-- Quadratic Gauss sum with an additional negative linear term. -/
@[expose] def affine (χ : Phase K) (u a : F) : K := ∑ s : F, χ.val (u*s^2 - a*s)

private theorem complete {u v : F} (hu : u*v = 1) (a s : F) :
    u*s^2 - a*s = u*(s + 2*v*a)^2 + v*a^2 := by
  have hz : (5 : F) = 0 := by decide
  linear_combination (-(4*a*s + 4*v*a^2)) * hu - (a*s + v*a^2) * hz

theorem affine_eq (χ : Phase K) {u v : F} (hu : u*v = 1) (a : F) :
    affine χ u a = G χ u * χ.val (v*a^2) := by
  unfold affine G
  rw [← Equiv.sum_comp (shift (2*v*a)) (fun s => χ.val (u*s^2)), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  change χ.val (u*s^2 - a*s) = χ.val (u*(s + 2*v*a)^2) * χ.val (v*a^2)
  rw [complete hu, χ.add]

end BHP3Rect.Gauss
