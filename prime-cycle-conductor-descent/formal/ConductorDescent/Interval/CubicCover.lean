module

public import ConductorDescent.Interval.CubicProduct

/-!
# Testing a cubic on sums of three basis vectors

Include a zero vector in the list of generators.
Vanishing at sums of d generators makes each first
difference vanish at sums of d − 1 generators.
Induction then gives invariance under all translations.
-/

public section

namespace ConductorDescent.Interval.Cubic

universe u v

open Nine Finset

/-- The twenty-three generators include the zero vector. -/
@[expose]
def basis (i : Fin 23) : Params := fun j => if j.val = i.val then 1 else 0

/-- A test on sums, allowing repetitions. -/
@[expose]
def Cover : ℕ → (Params → F) → Prop
  | 0, f => f 0 = 0
  | n+1, f => ∀ i, Cover n (fun x => f (x + basis i))

variable {f g : Params → F} {n : ℕ}

private theorem Cover.lower (h : Cover (n+1) f) : Cover n f := by
  have zero : basis 22 = 0 := by
    ext j
    exact ite_eq_right (show j.val ≠ (22 : Fin 23).val by change j.val ≠ 22; omega)
  simpa only [zero,add_zero] using h 22

private theorem Cover.sub (a : Cover n f) (b : Cover n g) :
    Cover n (fun x => f x - g x) := by
  induction n generalizing f g with
  | zero => exact sub_eq_zero.mpr (Eq.trans a (Eq.symm b))
  | succ _ ih => exact fun i => ih (a i) (b i)

private theorem fixed (h : ∀ i x, f (x + basis i) = f x) (p : Params) :
    f p = f 0 := by
  let term (i : Fin 22) : Params := fun j => p i * basis i.castSucc j
  have step (i : Fin 22) (x : Params) : f (x + term i) = f x := by
    rcases (by decide : ∀ a : F, a = 0 ∨ a = 1 ∨ a = 1+1) (p i) with z | o | t
    · have eq : term i = 0 := funext fun _ => by simp [term,z]
      rw [eq,add_zero]
    · have eq : term i = basis i.castSucc := funext fun _ => by simp [term,o]
      rw [eq,h]
    have eq : term i = basis i.castSucc + basis i.castSucc :=
      funext fun _ => by simp [term,t,add_mul]
    rw [eq,← add_assoc,h,h]
  have full : (∑ i, term i) = p := by
    ext j
    rw [Finset.sum_apply j univ term]
    simp only [term,basis,Fin.val_castSucc,Fin.val_inj,mul_ite,
      mul_one,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]
  have all (s : Finset (Fin 22)) : f (∑ i ∈ s, term i) = f 0 := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]
    | @insert i s hi ih => rw [sum_insert hi,add_comm,step,ih]
  exact full ▸ all univ

theorem Degree.vanish (d : Degree n f) (h : Cover n f) : ∀ x, f x = 0 := by
  induction n generalizing f with
  | zero =>
    intro x
    have eq : f x = f 0 := by simpa using d x 0
    exact eq.trans h
  | succ n ih =>
    have step (i : Fin 23) (x : Params) : f (x + basis i) = f x :=
      sub_eq_zero.mp (ih (d (basis i)) ((h i).sub h.lower) x)
    have zero (k : ℕ) (h : Cover k f) : f 0 = 0 := by
      induction k with
      | zero => exact h
      | succ _ ih => exact ih h.lower
    exact fun p => (fixed step p).trans (zero _ h)

end ConductorDescent.Interval.Cubic
