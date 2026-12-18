module

public import ConductorDescent.Boundary.CyclotomicRing

/-!
# First moments in an abelian quotient

At a crossing from `x` to `y = x * s`, the projected lag is `π y - π x`.
Weighting each lag by this difference turns a crossing sum into a difference
of moments. The two blocks have weights zero and minus one, so only the
moment of the moving cycle remains. The proof uses the integral tensor
product, retaining torsion in the quotient.
-/

public section

namespace ConductorDescent.Boundary

universe u v w

open Finset
open scoped TensorProduct

variable {G : Type u} [Group G] [Fintype G]
  {Q : Type v} [AddCommGroup Q]
  {E : Type w} [CommRing E]

/-- Write the target of the quotient map additively. -/
abbrev project (π : G →* Multiplicative Q) (x : G) : Q := Multiplicative.toAdd (π x)

omit [Fintype G] in
@[simp] theorem project_one (π : G →* Multiplicative Q) : project π 1 = 0 := map_one π

omit [Fintype G] in
@[simp] theorem project_mul (π : G →* Multiplicative Q) (x y : G) :
    project π (x * y) = project π x + project π y := map_mul π x y

omit [Fintype G] in
theorem project_surjective {π : G →* Multiplicative Q} (onto : Function.Surjective π) :
    Function.Surjective (project π) :=
  Multiplicative.toAdd.surjective.comp onto

/-- Sum over right-lag pairs with the conjugation already included in `F`. -/
@[expose]
def crossing (U F : G → E) (s : G) : E := ∑ x, U x * F (x * s)

/-- Sum the tensors of each entry with its projected site. -/
private noncomputable def projectedMoment (π : G →* Multiplicative Q) (W : G → E) :
    TensorProduct ℤ E Q := ∑ x, W x ⊗ₜ[ℤ] project π x

private theorem moments_cancel (π : G →* Multiplicative Q) {A B : G → E}
    (h : ∀ s, A s + B s = 0) : projectedMoment π A + projectedMoment π B = 0 := by
  unfold projectedMoment
  rw [← sum_add_distrib]
  simp [← TensorProduct.add_tmul, h]

private theorem projectedMoment_crossing (π : G →* Multiplicative Q) (U F : G → E) :
    projectedMoment π (crossing U F) =
      projectedMoment π (fun y => weight U * F y) -
      projectedMoment π (fun x => U x * weight F) := by
  have hshift (x : G) :
      (∑ s : G, (U x * F (x * s)) ⊗ₜ[ℤ] project π s) =
        ∑ y : G, (U x * F y) ⊗ₜ[ℤ] (project π y - project π x) := by
    have he := Equiv.sum_comp (Equiv.mulLeft x)
      (fun y => (U x * F y) ⊗ₜ[ℤ] (project π y - project π x))
    change (∑ s : G, (U x * F (x * s)) ⊗ₜ[ℤ] (project π (x * s) - project π x)) = _ at he
    simpa only [project_mul, add_sub_cancel_left] using he
  unfold projectedMoment crossing weight
  simp_rw [TensorProduct.sum_tmul]
  rw [Finset.sum_comm]
  simp_rw [hshift, TensorProduct.tmul_sub, Finset.sum_sub_distrib]
  simp_rw [Finset.sum_mul, Finset.mul_sum, TensorProduct.sum_tmul]
  congr 1
  exact Finset.sum_comm

private theorem projectedMoment_crossing_normalized (π : G →* Multiplicative Q)
    (U F : G → E) (hU : weight U = 0) (hF : weight F = -1) :
    projectedMoment π (crossing U F) = projectedMoment π U := by
  rw [projectedMoment_crossing, hU, hF]
  simp [projectedMoment, TensorProduct.neg_tmul]

private theorem projectedMoment_crossing_reverse (π : G →* Multiplicative Q)
    (F V : G → E) (hF : weight F = -1) (hV : weight V = 0) :
    projectedMoment π (crossing F V) = -projectedMoment π V := by
  rw [projectedMoment_crossing, hF, hV]
  simp [projectedMoment, TensorProduct.neg_tmul]

variable [DecidableEq G]

private theorem projected_cycle_mapped (π : G →* Multiplicative Q) (p : ℕ) (u : Fin p → G)
    (κ : CycloRing p →+* CycloRing p) :
    projectedMoment π (fun x => κ (cycleWord p u x)) =
      ∑ b : Fin p, κ (alpha p ^ b.val) ⊗ₜ[ℤ] project π (u b) := by
  unfold projectedMoment cycleWord
  simp_rw [map_sum, TensorProduct.sum_tmul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  have h (x : G) :
      κ (if u b = x then alpha p ^ b.val else 0) ⊗ₜ[ℤ] project π x =
        if u b = x then κ (alpha p ^ b.val) ⊗ₜ[ℤ] project π (u b) else 0 := by
    by_cases hx : u b = x <;> simp [hx]
  simp_rw [h]
  simp

private theorem projected_cycle_moment (π : G →* Multiplicative Q) (p : ℕ) (u : Fin p → G) :
    projectedMoment π (cycleWord p u) =
      cycleMoment p (fun i => project π (u i)) := by
  simpa [cycleMoment] using projected_cycle_mapped π p u (RingHom.id _)

private theorem projected_conj_cycle_moment (π : G →* Multiplicative Q)
    {p : ℕ} (hp : p.Prime) (u : Fin p → G) :
    projectedMoment π (fun x => conjugate hp (cycleWord p u x)) =
      cycleMoment p (fun i => project π (u (-i))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [projected_cycle_mapped]
  have eq := Equiv.sum_comp (Equiv.neg (Fin p))
    (fun i => (alpha p ^ i.val) ⊗ₜ[ℤ] project π (u (-i)))
  simpa only [conjugate_alpha_pow, cycleMoment, Equiv.neg_apply, neg_neg] using eq

omit [Group G] [DecidableEq G] in
private theorem weight_conj {p : ℕ} (hp : p.Prime) (W : G → CycloRing p) :
    weight (fun x => conjugate hp (W x)) = conjugate hp (weight W) :=
  (map_sum (conjugate hp) W univ).symm

omit [DecidableEq G] in
/-- Crossings can be calculated inside the integral ring before embedding in `ℂ`. -/
theorem coe_crossing {p : ℕ} (U F : G → CycloRing p) (s : G) :
    ((crossing U F s : CycloRing p) : ℂ) =
      crossing (fun x => (U x : ℂ)) (fun x => (F x : ℂ)) s := by
  let ι := (Algebra.adjoin ℤ ({root p} : Set ℂ)).val.toRingHom
  change ι (∑ x, U x * F (x * s)) = ∑ x, ι (U x) * ι (F (x * s))
  rw [map_sum]
  simp only [map_mul]

private theorem forward_moment (π : G →* Multiplicative Q)
    {p : ℕ} (hp : p.Prime) (u : Fin p → G) (F : G → CycloRing p) (hF : weight F = -1) :
    projectedMoment π (crossing (cycleWord p u) (fun x => conjugate hp (F x))) =
      cycleMoment p (fun j => project π (u j)) := by
  rw [projectedMoment_crossing_normalized π _ _ (cycleWord_weight hp u) ?_,
    projected_cycle_moment]
  rw [weight_conj, hF, map_neg, map_one]

private theorem reverse_moment (π : G →* Multiplicative Q)
    {p : ℕ} (hp : p.Prime) (v : Fin p → G) (H : G → CycloRing p) (hH : weight H = -1) :
    projectedMoment π (crossing H (fun x => conjugate hp (cycleWord p v x))) =
      -cycleMoment p (fun j => project π (v (-j))) := by
  rw [projectedMoment_crossing_reverse π _ _ hH ?_, projected_conj_cycle_moment]
  rw [weight_conj, cycleWord_weight hp v, map_zero]

/-- Equal orientations give a reflection of the positions in the quotient. -/
theorem equal_sign_projected_locations (π : G →* Multiplicative Q)
    {p : ℕ} (hp : p.Prime) (u v : Fin p → G) (F H : G → CycloRing p)
    (hF : weight F = -1) (hH : weight H = -1)
    (h : ∀ s, crossing (cycleWord p u) (fun x => conjugate hp (F x)) s +
      crossing (cycleWord p v) (fun x => conjugate hp (H x)) s = 0) :
    ∃ c, ∀ j, project π (u j) + project π (v j) = c := by
  have zero := moments_cancel π h
  rw [forward_moment π hp u F hF, forward_moment π hp v H hH] at zero
  apply constant_of_moment_zero hp (fun j => project π (u j) + project π (v j))
  simpa only [cycleMoment, TensorProduct.tmul_add, sum_add_distrib] using zero

/-- Opposite orientations give a translation after reversing the second exponent. -/
theorem opposite_sign_projected_locations (π : G →* Multiplicative Q)
    {p : ℕ} (hp : p.Prime) (u v : Fin p → G) (F H : G → CycloRing p)
    (hF : weight F = -1) (hH : weight H = -1)
    (h : ∀ s, crossing (cycleWord p u) (fun x => conjugate hp (F x)) s +
      crossing H (fun x => conjugate hp (cycleWord p v x)) s = 0) :
    ∃ c, ∀ j, project π (u j) - project π (v (-j)) = c := by
  have zero := moments_cancel π h
  rw [forward_moment π hp u F hF, reverse_moment π hp v H hH, ← sub_eq_add_neg] at zero
  apply constant_of_moment_zero hp (fun j => project π (u j) - project π (v (-j)))
  simpa only [cycleMoment, TensorProduct.tmul_sub, sum_sub_distrib] using zero

end ConductorDescent.Boundary
