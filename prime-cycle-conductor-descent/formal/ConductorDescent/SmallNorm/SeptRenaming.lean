module

public import ConductorDescent.SmallNorm.SeptClock
public import ConductorDescent.SmallNorm.SeptLabels
public import ConductorDescent.SmallNorm.FibreEncoding

/-!
# Changing the names in an encoding

A name change preserves the histogram and the initial symbol.
Pull the representatives back along the induced permutation
of the classes, undoing the accompanying rotations.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

open Boundary Finset

variable {d : Bool} {k f : ℕ} {t : Fin 18} {W : Fin 10 → ℕ}
  {H : ℕ → ℂ} {U : Fin 10 → ℂ}

theorem move_sites (a : Encoding k t U W H) (g : Action d) :
    Encoding k t (U ∘ site g) (W ∘ site g) H := by
  let e := Equiv.ofBijective (site g)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨site_injective g, rfl⟩)
  refine ⟨a.bases, ?_, ?_, fun i => a.value _⟩
  · change univ.val.map (W ∘ e) = _
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv, a.bag]
  rw [Function.comp_apply, site_zero, a.head]

private def back (f i : ℕ) :=
  if Time.digit f 0 / 3 = i then 0 else if Time.digit f 1 / 3 = i then 1 else
    if Time.digit f 2 / 3 = i then 2 else 3

private theorem labels : ∀ t : Fin 18, ∀ r : Fin (fan t),
    let f := label t r
    (shape t).map (rename f) = shape t ∧ rename f (seed t).head = (seed t).head ∧
      ∀ i : Fin (seed t).groups, back f i < (seed t).groups ∧
        Time.digit f (back f i) / 3 = i.val ∧ back f (Time.digit f i / 3) = i.val := by
  decide +kernel

theorem rename_word (a : Encoding k t U W H) (dvd : 3 ∣ k) (r : Fin (fan t)) :
    ∃ K, Encoding k t U (rename (label t r) ∘ W) K := by
  let f := label t r
  let K (i : ℕ) := H (back f i) * root 3 ^ (3 - Time.digit f (back f i) % 3)
  obtain ⟨bag, head, inv⟩ := labels t r
  have bound (i : ℕ) (hi : i < (seed t).groups) : back f i < (seed t).groups :=
    (inv ⟨i, hi⟩).1
  have cube (i : ℕ) : K i ^ 3 = H (back f i) ^ 3 := by
    unfold K
    rw [mul_pow, period_cube, mul_one]
  have b := a.bases
  have bs : Bases k (seed t).groups K := by
    refine ⟨b.odd, b.pos, b.bound, ?_, ?_⟩
    · intro i hi
      change K i ^ k = 1
      unfold K
      rw [mul_pow, letter_of_dvd dvd (period_cube _), mul_one]
      exact b.root _ (bound i hi)
    intro i j hi hj eq
    rw [cube, cube] at eq
    have same := b.separate _ _ (bound i hi) (bound j hj) eq
    exact (inv ⟨i, hi⟩).2.1.symm.trans
      ((congrArg (fun v => Time.digit f v / 3) same).trans (inv ⟨j, hj⟩).2.1)
  refine ⟨K, bs, ?_, ?_, ?_⟩
  · rw [← Multiset.map_map, a.bag, bag]
  · rw [Function.comp_apply, a.head, head]
  intro i
  let x := W i
  have low : x / 3 < (seed t).groups := by have : x < 3 * (seed t).groups := a.small i; omega
  have same : back f (Time.digit f (x / 3) / 3) = x / 3 := (inv ⟨x / 3, low⟩).2.2
  have eq : rename f x / 3 = Time.digit f (x / 3) / 3 := by dsimp only [rename]; omega
  rw [a.value]
  change letter H x = letter K (rename f x)
  rw [letter, letter, eq]
  unfold K
  rw [same, mul_assoc, ← pow_add]
  rw [period (3 - _ + _), show (3 - Time.digit f (x / 3) % 3 + rename f x % 3) % 3 = x % 3
    by dsimp only [rename]; omega]

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
