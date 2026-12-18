module

public import ConductorDescent.Interval.TrianglePhases
public import ConductorDescent.Interval.TriangleExterior

/-!
# Excluding a nontrivial ninth-root phase

For a triple of ninth-root phases the exponents modulo three are the
three phase classes. On the twelve layouts, a single target cube gives
a statistic that cannot vanish alone or in a pair.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary

theorem root_cube : root 9 ^ 3 = root 3 := by
  unfold root
  rw [← Complex.exp_natCast_mul]
  congr 1
  norm_num
  ring

theorem cube_ne : root 9 ^ 3 ≠ 1 := by
  rw [root_cube]
  exact (root_primitive 3 (by decide)).ne_one (by decide)

theorem by_exponent (e : Fin 9) :
    (root 9 ^ e.val) ^ 3 = root 3 ^ (e.val % 3) := by
  rw [pow_right_comm, root_cube, ← pow_mod_orderOf (root 3),
    ← (root_primitive 3 (by decide)).eq_orderOf]

theorem quotient (a b : Fin 9) :
    root 9 ^ a.val / root 9 ^ b.val = root 9 ^ (a - b).val := by
  have test : ∀ i j : Fin 9, i.val ≡ (i - j).val + j.val [MOD 9] := by decide
  have p := root_primitive 9 (by decide)
  rw [div_eq_iff (pow_ne_zero _ (p.ne_zero (by decide))), ← pow_add]
  exact pow_eq_pow_of_modEq (test a b) p.pow_eq_one

private theorem formula {f : Fin 3 → ℂ} (pal : Palette f) {a b : Fin 9}
    (read : ∀ i, f i = root 9 ^ (![0, a, b] i).val) (W : Code) :
    score false (root 9) (value f ∘ W) = ninth W a b := by
  let e := ![0, a, b]
  have eq (i j : Fin 3) : f i / f j = root 9 ^ (e i - e j).val := by
    rw [read, read, quotient]
  have item (t : Fin 3) (x y : Symbol) :
      measure false (root 9) t (value f x / value f y) =
      let z := e x.1 - e y.1
      if z.val % 3 = 1 then weight false t (x.2 - y.2 + ⟨z.val / 3, by omega⟩)
      else 0 := by
    let z := e x.1 - e y.1
    change _ = if z.val % 3 = 1 then _ else _
    split
    next yes =>
      apply shifted false ((root_primitive 9 (by decide)).ne_zero (by decide))
      rw [eq, ← root_cube, ← pow_mul]
      change root 9 ^ z.val = root 9 * root 9 ^ (3 * (z.val / 3))
      exact (congrArg (root 9 ^ ·) (show z.val = 1 + 3 * (z.val / 3) by omega)).trans
        (by rw [pow_add, pow_one])
    next no =>
      apply measure_away
      rw [div_pow, value_cube, value_cube, ← div_pow, eq, by_exponent, root_cube]
      exact fun h => no ((root_primitive 3 (by decide)).pow_inj (Nat.mod_lt _ (by decide))
        (by decide : 1 < 3) (h.trans (pow_one _).symm))
  rw [score_symbols pal]
  unfold ninth
  apply congrArg (fun q => statistic q W)
  funext t x y
  exact item t x y

/-- A row with an admissible ninth-root presentation is ternary or has
an external score whose residue is allowed and whose negative is excluded. -/
theorem ninth_score {W : Fin 8 → ℂ} {f : Fin 3 → ℂ} (p : Presents W f) (nine : IsRow 9 f) :
    (IsRow 3 W ∧ score false (root 9) W = 0) ∨ separates (score false (root 9) W) := by
  rcases p with ⟨simple, _⟩ | ⟨pal, i, hi, rfl⟩
  · exact .inl ⟨simple, ternary_score simple cube_ne⟩
  obtain ⟨a, ha, ea⟩ := (root_primitive 9 (by decide)).eq_pow_of_pow_eq_one (nine 1)
  obtain ⟨b, hb, eb⟩ := (root_primitive 9 (by decide)).eq_pow_of_pow_eq_one (nine 2)
  let u : Fin 9 := ⟨a, ha⟩
  let v : Fin 9 := ⟨b, hb⟩
  let e := ![0, u, v]
  have read (j : Fin 3) : f j = root 9 ^ (e j).val := by
    fin_cases j
    · exact pal.1.trans (pow_zero _).symm
    · exact ea.symm
    · exact eb.symm
  have inj : Function.Injective (fun j => (e j).val % 3) := by
    intro c d eq
    change (e c).val % 3 = (e d).val % 3 at eq
    apply pal.2.2
    change f c ^ 3 = f d ^ 3
    rw [read, read, by_exponent, by_exponent, eq]
  right
  rw [formula pal (a := u) (b := v) read]
  exact ninth_test i hi u v (fun h => (by decide : (1 : Fin 3) ≠ 0) (inj h))
    (fun h => (by decide : (2 : Fin 3) ≠ 0) (inj h))
    (fun h => (by decide : (1 : Fin 3) ≠ 2) (inj h))

end ConductorDescent.Interval.Triangles
