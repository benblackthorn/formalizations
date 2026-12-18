module

public import ConductorDescent.Interval.TrianglePhases
import ConductorDescent.Interval.TriangleExterior

/-!
# Each external direction that occurs has at least three suppliers

At a fixed nonidentity quotient of the phase cubes, only the directed
edges with this quotient contribute to the score. Each is admitted by
the external test, which forbids cancellation with just one or two such
edges, including edges supplied by different rows.
-/

public section

namespace ConductorDescent.Interval.Triangles

/-- Directed edges with quotient d. -/
@[expose]
noncomputable def edges (X : Fin 3 → ℂ) (d : ℂ) : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter (fun e => X e.1 / X e.2 = d)

/-- The cubes of the three phase representatives. -/
@[expose]
def cubes (f : Fin 3 → ℂ) : Fin 3 → ℂ := fun i => f i ^ 3

/-- Both rows together supply at least three directed edges for each
nonidentity quotient that occurs. -/
@[expose]
def Rich (X Y : Fin 3 → ℂ) : Prop :=
  ∀ d, d ≠ 1 → 0 < (edges X d).card + (edges Y d).card →
    3 ≤ (edges X d).card + (edges Y d).card

variable {W : Fin 8 → ℂ} {f : Fin 3 → ℂ} {z : ℂ}

private theorem split_statistic (W : Code) (F : Fin 3 → Symbol → Symbol → ℕ)
    (E : Finset (Fin 3 × Fin 3)) (van : ∀ t a b, (a.1, b.1) ∉ E → F t a b = 0) :
    statistic F W = ∑ e ∈ E,
      statistic (fun t a b => if (a.1, b.1) = e then F t a b else 0) W := by
  have each (t a b) :
      (∑ e ∈ E, if (a.1, b.1) = e then F t a b else 0) = F t a b := by
    rw [Finset.sum_ite_eq]
    split
    · rfl
    · exact (van t a b ‹_›).symm
  unfold statistic
  rw [Finset.sum_comm (s := E)]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_add_distrib, each, Finset.sum_comm (s := E)]
  simp only [each]

private theorem contribution (p : Presents W f) (nz : z ≠ 0) (ne : z ^ 3 ≠ 1) :
    ∃ F : Fin 3 × Fin 3 → ℕ, score false z W = ∑ e ∈ edges (cubes f) (z ^ 3), F e ∧
      ∀ e ∈ edges (cubes f) (z ^ 3), separates (F e) := by
  rcases p with ⟨plain, rfl⟩ | ⟨pal, i, hi, rfl⟩
  · have empty : edges (cubes 1) (z ^ 3) = ∅ := by simp [edges, cubes, Ne.symm ne]
    exact ⟨fun _ => 0, by simp [ternary_score plain ne], by simp [empty]⟩
  let F := fun t x y => measure false z t (value f x / value f y)
  let E := edges (cubes f) (z ^ 3)
  have van (t : Fin 3) (a b : Symbol) (h : (a.1, b.1) ∉ E) : F t a b = 0 := by
    apply measure_away
    rw [div_pow, value_cube, value_cube]
    exact fun he => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
  refine ⟨_, (score_symbols pal (distinct i) false z).trans
    (split_statistic (distinct i) F E van), ?_⟩
  rintro ⟨s, u⟩ hit
  have quot : f s ^ 3 / f u ^ 3 = z ^ 3 := (Finset.mem_filter.mp hit).2
  have diff : s ≠ u := by
    rintro rfl
    exact ne (quot.symm.trans (div_self (pow_ne_zero _ (pal.2.1 s))))
  rw [← div_pow] at quot
  obtain ⟨d, hd⟩ := same_cube nz quot
  have term (t : Fin 3) (a b : Symbol) :
      (if (a.1, b.1) = (s, u) then F t a b else 0) =
      if a.1 = s ∧ b.1 = u then weight false t (a.2 - b.2 + d) else 0 := by
    simp only [Prod.mk.injEq]
    split
    next h => exact shifted false nz t a b d (by rw [h.1, h.2]; exact hd)
    · rfl
  simp only [term]
  exact crossing_test i hi s u diff d

private theorem three {α : Type} [DecidableEq α] (E : Finset α) (F : α → ℕ)
    (test : ∀ e ∈ E, separates (F e)) (zero : 521 ∣ ∑ e ∈ E, F e) (pos : 0 < E.card) :
    3 ≤ E.card := by
  by_contra! small
  have : E.card = 1 ∨ E.card = 2 := by omega
  rcases this with one | two
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp one
    rw [Finset.sum_singleton] at zero
    exact (test x (by simp)).not_dvd zero
  · obtain ⟨x, y, ne, rfl⟩ := Finset.card_eq_two.mp two
    rw [Finset.sum_insert (by simp [ne]), Finset.sum_singleton] at zero
    exact (test x (by simp)).no_pair (test y (by simp)) zero

theorem rich {V : Fin 8 → ℂ} {g : Fin 3 → ℂ} (p : Presents W f) (q : Presents V g)
    (zero : ∀ z, 521 ∣ score false z W + score false z V) : Rich (cubes f) (cubes g) := by
  intro d ne pos
  have lift {h : Fin 3 → ℂ} {U : Fin 8 → ℂ} (r : Presents U h)
      (hd : 0 < (edges (cubes h) d).card) : ∃ z : ℂ, z ≠ 0 ∧ z ^ 3 = d := by
    obtain ⟨⟨i, j⟩, hit⟩ := Finset.card_pos.mp hd
    exact ⟨h i / h j, div_ne_zero (r.nonzero i) (r.nonzero j),
      (div_pow _ _ _).trans (Finset.mem_filter.mp hit).2⟩
  obtain ⟨z, nz, rfl⟩ := (Nat.add_pos_iff_pos_or_pos.mp pos).elim (lift p) (lift q)
  obtain ⟨F, l, left⟩ := contribution p nz ne
  obtain ⟨G, r, right⟩ := contribution q nz ne
  let E := (edges (cubes f) (z ^ 3)).disjSum (edges (cubes g) (z ^ 3))
  have size : E.card = _ := Finset.card_disjSum _ _
  rw [← size] at pos ⊢
  refine three E (Sum.elim F G) ?_ ?_ pos
  · intro e hit
    rcases Finset.mem_disjSum.mp hit with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact left a ha
    · exact right b hb
  · rw [Finset.sum_disjSum]
    simpa only [Sum.elim_inl, Sum.elim_inr, l, r] using zero z

end ConductorDescent.Interval.Triangles
