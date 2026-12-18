module

public import ConductorDescent.SmallNorm.TernaryLong

/-!
# Comparisons involving a two-class reading

A class occupied three times in one column cannot finish with
three, four or six occurrences. Against a triangle, the two
opposite directions must agree with the long directions. Both
short sides then have to join the long side. The column counts
at size eight force three distinct fifth powers, contradicting
the product around the triangle.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary.DenseCases

variable {P Q : Tally} {x y z w : ℂ}

private theorem singles (a : Single P) (b : Single Q) (h : Paired P Q) : False := by
  obtain ⟨q, axis, e⟩ := a.present
  have := b.small q axis
  have ok := h _ axis (by omega)
  unfold Balance at ok
  omega

private theorem double_single (a : Double P x) (b : Single Q) (h : Paired P Q) : False := by
  obtain ⟨m, n⟩ := a.multiplicity
  have := b.small x a.axis
  have ok := h _ a.axis (by omega)
  unfold Balance at ok
  omega

private theorem doubles (a : Double P x) (b : Double Q y) (h : Paired P Q) : False := by
  obtain ⟨m, n⟩ := a.multiplicity
  have := b.sizes 15 (.inr rfl) a.axis
  have ok := h _ a.axis (by omega)
  unfold Balance at ok
  omega

private theorem triangle_single (p : Triangle P x y z) (a : Single Q)
    (h : Paired P Q) : False := by
  have := p.needs_three h
  have := a.small _ p.long.inv
  omega

private theorem coincide (p : Triangle P x y z) (d : Double Q w) (h : Paired P Q) :
    w ^ 15 = z ^ 15 ∨ (w⁻¹) ^ 15 = z ^ 15 := by
  have e := p.needs_three h
  rw [d.count 15 (.inr rfl) _ p.long.inv] at e
  have a := hit_le 15 z⁻¹ w
  have b := hit_le 15 z⁻¹ w⁻¹
  by_cases u : hit 15 z⁻¹ w = 1
  · exact .inr (inv_cross (pos_of_hit u))
  left
  have v : (w⁻¹) ^ 15 = (z⁻¹) ^ 15 := pos_of_hit (by omega)
  simpa using inv_cross v

private theorem attached (p : Triangle P x y z) (d : Double Q w) (h : Paired P Q) :
    x ^ 15 = z ^ 15 := by
  by_contra ne
  have eq : Q 15 x = 0 := by
    have diff : w ^ 15 ≠ x ^ 15 ∧ (w⁻¹) ^ 15 ≠ x ^ 15 := by
      rcases coincide p d h with a | b
      · rw [inv_eq a, a]
        exact ⟨Ne.symm ne, p.left_ne.symm⟩
      have a : w ^ 15 = (z⁻¹) ^ 15 := by simpa using inv_eq b
      rw [b, a]
      exact ⟨p.left_ne.symm, Ne.symm ne⟩
    rw [d.count _ (.inr rfl) _ p.left, hit_neg diff.1, hit_neg diff.2]
  have count := p.short p.left ne p.left_ne
  rw [hit_self] at count
  have := hit_le 15 x y
  have ok := h _ p.left (by omega)
  unfold Balance at ok
  omega

private theorem full (p : Triangle P x y z) (d : Double Q w) (h : Paired P Q) :
    P 15 z + Q 15 z = 8 := by
  have a := p.principal.1
  rw [hit_pos (attached p d h), hit_pos (attached p.flip d h)] at a
  have b := d.sizes 15 (.inr rfl) p.long
  have zero : Q 15 z ≠ 0 := by
    rw [d.count 15 (.inr rfl) _ p.long]
    rcases coincide p d h with e | e <;> rw [hit_pos e] <;> omega
  omega

private theorem different (p : Triangle P x y z) (d : Double Q w) (h : Paired P Q) :
    x ^ 5 ≠ z ^ 5 := by
  have total := full p d h
  have a := p.principal.2
  have b := d.sizes 5 (.inl rfl) p.long
  have l := hit_le 5 z x
  have r := hit_le 5 z y
  have ok := h _ p.long (by omega)
  unfold Balance at ok
  exact neg_of_hit (by omega)

private theorem triangle_double (p : Triangle P x y z) (d : Double Q w)
    (h : Paired P Q) : False := by
  have a := attached p d h
  have b := attached p.flip d h
  have c := different p d h
  have e := different p.flip d h
  apply p.not_distinct a b c e
  intro eq
  have total : P 15 x + Q 15 x = 8 := by
    have val := full p d h
    rw [p.count _ (.inr rfl) _ p.long, d.count _ (.inr rfl) _ p.long] at val
    rw [p.count _ (.inr rfl) _ p.left, d.count _ (.inr rfl) _ p.left]
    unfold hit at val ⊢
    simp only [a] at val ⊢
    exact val
  have n : P 5 x = 2 := by
    rw [p.count _ (.inl rfl) _ p.left, hit_self, hit_pos eq.symm, hit_neg c.symm,
      hit_neg (lift_ne p.left_ne.symm)]
  have m := d.sizes 5 (.inl rfl) p.left
  have ok := h _ p.left (by omega)
  unfold Balance at ok
  omega

theorem exclude (a : Shape P) (b : Shape Q) (h : Paired P Q) : False := by
  rcases a with p | ⟨x, p⟩ | ⟨x, y, z, p⟩ <;>
    rcases b with q | ⟨u, q⟩ | ⟨u, v, w, q⟩
  · exact singles p q h
  · exact double_single q p h.swap
  · exact triangle_single q p h.swap
  · exact double_single p q h
  · exact doubles p q h
  · exact triangle_double q p h.swap
  · exact triangle_single p q h
  · exact triangle_double p q h
  exact exclude_triangles p q h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary.DenseCases
