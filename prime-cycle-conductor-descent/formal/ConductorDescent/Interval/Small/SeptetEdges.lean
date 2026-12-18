module

public import ConductorDescent.Interval.Small.SeptetLabels

/-!
# At most two directed differences over a fixed nonidentity fifth root
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}
variable {a b c d u v w z : ℂ}


/-- The two orientations of an edge. -/
@[expose]
def EitherWay (x y : ℂ) : Prop := x = y ∨ x = y⁻¹

theorem inv_ne (hd : d ^ 5 = 1) (ne : d ≠ 1) : d ≠ d⁻¹ := by
  have nz : d ≠ 0 := by rintro rfl; norm_num at hd
  intro h
  have sq : d ^ 2 = 1 := by rw [sq]; exact (congrArg (d * ·) h).trans (mul_inv_cancel₀ nz)
  exact ne (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 5 2)
    (orderOf_dvd_of_pow_eq_one hd) (orderOf_dvd_of_pow_eq_one sq)))

theorem missing (hd : d ^ 5 = 1) (ne : d ≠ 1)
    (l : EitherWay a d) (r : EitherWay b d) : ¬ EitherWay (a / b) d := by
  have nz : d ≠ 0 := by rintro rfl; norm_num at hd
  have i1 : d⁻¹ ≠ 1 := by simpa using ne
  have square : d * d ≠ d := fun e => ne (mul_left_cancel₀ nz (e.trans (mul_one d).symm))
  have cube : d * d ≠ d⁻¹ := by
    intro h
    exact ne (kill (by decide) hd (by rw [pow_succ, sq, h, inv_mul_cancel₀ nz]))
  rcases l with rfl|rfl <;> rcases r with rfl|rfl
  · rw [div_self nz]
    exact fun h => h.elim (Ne.symm ne) (Ne.symm i1)
  · rw [div_inv_eq_mul]
    exact fun h => h.elim square cube
  · rw [div_eq_mul_inv, ← mul_inv]
    rintro (h|h)
    · exact cube ((inv_eq_iff_eq_inv).mp h)
    exact square (inv_inj.mp h)
  rw [div_self (inv_ne_zero nz)]
  exact fun h => h.elim (Ne.symm ne) (Ne.symm i1)

private noncomputable def pick (d : ℂ) (m : ℕ) (a : ℂ) : ℂ :=
  if a ^ m = d then a else a⁻¹

private theorem select (hd : d ^ 5 = 1) (ne : d ≠ 1) (h : z ^ m = d) (e : EitherWay z a) :
    EitherWay (a ^ m) d ∧ z = pick d m a := by
  rcases e with rfl|rfl
  · exact ⟨.inl h, by rw [pick, ite_eq_left h]⟩
  rw [inv_pow, inv_eq_iff_eq_inv] at h
  exact ⟨.inr h, by rw [pick, ite_eq_right (h ▸ (inv_ne hd ne).symm : a ^ m ≠ d)]⟩

/-- At a fixed nonidentity fifth root one cannot use all three edges. -/
theorem directed (hd : d ^ 5 = 1) (ne : d ≠ 1) (m : ℕ) (a b : ℂ) :
    ∃ u v : ℂ, ∀ z : ℂ, z ^ m = d →
      EitherWay z a ∨ EitherWay z b ∨ EitherWay z (a / b) → z = u ∨ z = v := by
  by_cases l : EitherWay (a ^ m) d
  · by_cases r : EitherWay (b ^ m) d
    · refine ⟨pick d m a, pick d m b, ?_⟩
      rintro z h (e|e|e)
      · exact .inl (select hd ne h e).2
      · exact .inr (select hd ne h e).2
      have hit := (select hd ne h e).1
      rw [div_pow] at hit
      exact (missing hd ne l r hit).elim
    refine ⟨pick d m a, pick d m (a / b), ?_⟩
    rintro z h (e|e|e)
    · exact .inl (select hd ne h e).2
    · exact (r (select hd ne h e).1).elim
    exact .inr (select hd ne h e).2
  refine ⟨pick d m b, pick d m (a / b), ?_⟩
  rintro z h (e|e|e)
  · exact (l (select hd ne h e).1).elim
  · exact .inl (select hd ne h e).2
  exact .inr (select hd ne h e).2

end ConductorDescent.Interval.Small.Septet
