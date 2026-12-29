module

public import Order25LinesAcross

/-! List the permitted row cycle types and show that all other types have zero fixed count. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit
open LegendrePairs.Order25.Lines renaming residues → labels5

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open Order25.RowIncidence.Geometry (Aff)

/-- Some bijection of row labels carries the map f to the permutation r by conjugation. -/
@[expose]
def Shadow (r : Equiv.Perm F) (f : F → F) : Prop :=
  ∃ j : Equiv.Perm F, ∀ s, r (j s) = j (f s)

/-- The permutation has the cycle type of negation, two transpositions and one fixed point. -/
@[expose]
def Opposite (r : Equiv.Perm F) : Prop := Shadow r (fun s => -s)
/-- The permutation is conjugate to doubling, with one four-cycle and one fixed point. -/
@[expose]
def Quarter (r : Equiv.Perm F) : Prop := Shadow r (fun s => 2*s)

/-- The identity, double transpositions, four-cycles and five-cycles are the permitted row types. -/
@[expose]
def Allowed (r : Equiv.Perm F) : Prop :=
  r = Equiv.refl _ ∨ Opposite r ∨ Quarter r ∨ Winds r

/-- The affine permutation with specified nonzero slope and translation. -/
@[expose]
noncomputable def turn (a b : F) (ha : a ≠ 0) : Equiv.Perm F :=
  _root_.Order25.RowIncidence.Geometry.act (⟨a,ha⟩,b) (Equiv.refl _)

/-- Cubing permutes the field of five elements and is its own inverse. -/
@[expose]
def cube : Equiv.Perm F where
  toFun x := x^3
  invFun x := x^3
  left_inv := by change ∀ s : F, (s^3)^3 = s; decide
  right_inv := by change ∀ s : F, (s^3)^3 = s; decide

/-- The two primitive fourth slopes are conjugate on the *row* axis.
    This is not an affine key change exchanging the two clock slopes. -/
theorem inverse_quarter {r : Equiv.Perm F} (h : Shadow r (fun s => 3*s)) :
    Quarter r := by
  obtain ⟨j,hj⟩ := h
  refine ⟨cube.trans j,?_⟩
  intro s
  change r (j (s^3)) = j ((2*s)^3)
  rw [hj]
  exact congrArg j ((by decide : ∀ x : F, 3*x^3 = (2*x)^3) s)

theorem centred {r p : Equiv.Perm F} {a b : F}
    (h : ∀ s, p (r s) = a*p s + b) (ha : a ≠ 1) :
    Shadow r (fun s => a*s) := by
  obtain ⟨c,hc⟩ := (by decide :
    ∀ u v : F, u ≠ 1 → ∃ x : F, u*x+v = x) a b ha
  refine ⟨(turn 1 c one_ne_zero).trans p.symm,?_⟩
  intro s
  apply p.injective
  change p (r (p.symm (1*s+c))) = p (p.symm (1*(a*s)+c))
  rw [h,p.apply_symm_apply,p.apply_symm_apply,one_mul,one_mul,mul_add,add_assoc,hc]

theorem affine_allowed {r : Equiv.Perm F} (hr : AffineRow r) : Allowed r := by
  obtain ⟨p,a,b,ha,h⟩ := hr
  by_cases he : a = 1
  · subst a
    by_cases hb : b = 0
    · subst b
      left
      apply Equiv.ext
      intro s
      apply p.injective
      simpa only [one_mul,add_zero,Equiv.refl_apply] using h s
    · refine Or.inr (Or.inr (Or.inr ?_))
      refine ⟨(turn b 0 hb).trans p.symm,?_⟩
      intro s
      apply p.injective
      change p (r (p.symm (b*s+0))) = p (p.symm (b*(s+1)+0))
      rw [h,p.apply_symm_apply,p.apply_symm_apply]
      ring
  have hc := centred h he
  rcases labels5 a with ea|ea|ea|ea|ea
  · exact (ha ea).elim
  · exact (he ea).elim
  · subst a
    exact Or.inr (Or.inr (Or.inl hc))
  · subst a
    exact Or.inr (Or.inr (Or.inl (inverse_quarter hc)))
  · subst a
    obtain ⟨j,hj⟩ := hc
    refine Or.inr (Or.inl ⟨j,?_⟩)
    intro s
    exact (hj s).trans (congrArg j ((by decide : ∀ x : F, 4*x = -x) s))

theorem excluded_zero (r : Equiv.Perm F) (a : Aff) (hr : ¬ Allowed r) :
    FourByFour.fixed act (r,a) = 0 :=
  impossible_row (r,a) (fun h => hr (affine_allowed h))

end LegendrePairs.Order25.Lines.Orbit
