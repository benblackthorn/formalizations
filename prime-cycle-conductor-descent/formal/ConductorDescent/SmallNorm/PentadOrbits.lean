module

public import ConductorDescent.SmallNorm.ParityColumns

/-!
# Cyclic orders on the two sides

Number a side from its first site by right multiplication by a
fixed shift of order five. On the first row choose that shift
so the next site is the second listed site. For each of the other
three sides only the starting site is prescribed.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Finset

universe u

variable {G : Type u} {s : G → Bool} {r : Fin 126} {t : Fin 10 ≃ G}

private theorem same (h : Aligned s r t) (v w : Bool) (i j : Fin 5) :
    s (t (slot r v i)) = s (t (slot r w j)) ↔ v = w := by
  obtain ⟨b, hb⟩ := h
  rw [hb, hb]
  cases b <;> cases v <;> cases w <;> decide

private theorem contains (h : Aligned s r t) (v : Bool) (x : G)
    (eq : s x = s (t (slot r v 0))) : ∃ i, t (slot r v i) = x := by
  obtain ⟨j, rfl⟩ := t.surjective x
  obtain ⟨⟨w, i⟩, rfl⟩ := (scheduling r).surjective j
  rw [scheduling_apply, same h] at eq
  exact ⟨i, by rw [scheduling_apply, eq]⟩

theorem sum_sites [Fintype G] {R : Type*} [AddCommMonoid R]
    (t : Fin 10 ≃ G) (r : Fin 126) (F : G → R) :
    ∑ x, F x = (∑ i, F (t (slot r true i))) + ∑ i, F (t (slot r false i)) := by
  rw [← Equiv.sum_comp t, ← Equiv.sum_comp (scheduling r),
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [scheduling_apply]

theorem Aligned.cross_sum {R : Type*} [AddCommGroup R] [Fintype G]
    (h : Aligned s r t) (W : ℂ → R) (A : G → ℂ) :
    crossing W A s = ∑ i, ∑ j,
      (W (A (t (slot r true i)) * star (A (t (slot r false j)))) +
        W (A (t (slot r false j)) * star (A (t (slot r true i))))) := by
  rw [crossing, sum_sites t r]
  simp only [sum_sites t r, same h, Bool.true_eq_false, Bool.false_eq_true, ite_true,
    ite_false, sum_const_zero, zero_add, add_zero, sum_add_distrib]
  rw [sum_comm (f := fun j i => W (A (t (slot r false j)) * star (A (t (slot r true i)))))]

variable [Group G] [Fintype G] {g : G}

theorem Aligned.start (matchup : Aligned s r t) (h : Sides s) :
    ∃ g, s g = true ∧ g ≠ 1 ∧ t (slot r true 0) * g = t (slot r true 1) := by
  let x := t (slot r true 0)
  let y := t (slot r true 1)
  have step : x * (x⁻¹ * y) = y := mul_inv_cancel_left x y
  refine ⟨x⁻¹ * y, (h.same x _).mp ?_, ?_, step⟩
  · rw [step]
    exact (same matchup _ _ _ _).mpr rfl
  intro eq
  rw [eq, mul_one] at step
  exact (by decide : (0 : Fin 5) ≠ 1) (slot_injective r true (t.injective step))

theorem Aligned.orders (matchup : Aligned s r t) (h : Sides s) (inside : s g = true)
    (ne : g ≠ 1) (v : Bool) :
    ∃ p, (t (slot r v 0) * g = t (slot r v 1) → p.val < 6) ∧
      Function.Bijective (order p) ∧
      ∀ i, t (slot r v (order p i)) = t (slot r v 0) * g ^ i.val := by
  let x := t (slot r v 0)
  have all (i : Fin 5) : ∃ j, t (slot r v j) = x * g ^ i.val :=
    contains matchup v _ (h.orbit inside x i.val)
  choose f hf using all
  have inj : Function.Injective f := by
    intro i j eq
    have e := (hf i).symm.trans ((congrArg (fun l => t (slot r v l)) eq).trans (hf j))
    have lo (i : Fin 5) : i.val < orderOf g := (h.order inside ne).symm ▸ i.isLt
    exact Fin.ext (pow_injOn_Iio_orderOf (lo i) (lo j) (mul_left_cancel e))
  have zero : f 0 = 0 := slot_injective r v (t.injective (by simpa [x] using hf 0))
  obtain ⟨p, small, read⟩ := order_choice zero inj
  refine ⟨p, fun step => small ?_, ?_, fun i => by rw [read, hf]⟩
  · apply slot_injective r v
    apply t.injective
    rw [hf, show (1 : Fin 5).val = 1 by rfl, pow_one]
    exact step
  rw [show order p = f from funext read]
  exact Finite.injective_iff_bijective.mp inj

omit [Fintype G] in
theorem orbit_add (ord : orderOf g = 5) (i j : Fin 5) :
    g ^ (i + j).val = g ^ i.val * g ^ j.val := by
  rw [Fin.val_add, ← pow_add, ← pow_mod_orderOf g (i.val + j.val), ord]

end ConductorDescent.SmallNorm.Time.Ten
