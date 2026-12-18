module

public import ConductorDescent.Interval.PentadWords

/-!
# Scaling the fifth coordinate

A common change of generator takes the first row into the
short list and preserves zero agreements at every lag.
-/

public section

namespace ConductorDescent.Interval.Pentad

open Digits Finset

universe u

variable {G : Type u} [Fintype G] {A B : G → Fin 5} {t : Fin 5}

private theorem bijective (ne : t ≠ 0) :
    Function.Bijective (t * ·) := by
  have h : ∀ t a b : Fin 5, t ≠ 0 → t*a = t*b → a = b := by decide +kernel
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun x y => h t x y ne,rfl⟩

/-- Multiply all exponents by a common unit. -/
@[expose]
def scale (t : Fin 5) (A : G → Fin 5) : G → Fin 5 := fun x => t * A x

theorem inventory_scale (ne : t ≠ 0) (A : G → Fin 5) (i : Fin 5) :
    (inventory (scale t A)).get (t*i) = (inventory A).get i := by
  simp only [inventory,Row.get_ofFn,scale,sites,(bijective ne).injective.eq_iff]

private theorem scaled {x y : Row} (ne : t ≠ 0) (h : inventory A = x)
    (eq : ∀ i, x.get i = y.get (t*i)) :
    inventory (scale t A) = y := by
  apply Row.get_injective
  funext i
  obtain ⟨j,rfl⟩ := (bijective ne).surjective i
  exact (inventory_scale ne A j).trans (h ▸ eq j)

private theorem scale_neg {i j : Fin 5} (ne : t ≠ 0) (r : inventory A = Row.negative i j) :
    inventory (scale t A) = Row.negative (t*i) (t*j) :=
  scaled ne r ((by decide +kernel : ∀ t i j : Fin 5, t ≠ 0 → ∀ u,
    (Row.negative i j).get u = (Row.negative (t*i) (t*j)).get (t*u)) t i j ne)

private theorem scale_pos {i : Fin 5} (ne : t ≠ 0) (r : inventory A = Row.positive i) :
    inventory (scale t A) = Row.positive (t*i) :=
  scaled ne r ((by decide +kernel : ∀ t i : Fin 5, t ≠ 0 → ∀ u,
    (Row.positive i).get u = (Row.positive (t*i)).get (t*u)) t i ne)

theorem Inventory.changeUnit (h : Inventory A) (ne : t ≠ 0) : Inventory (scale t A) := by
  rcases h with ⟨i,j,r⟩ | ⟨i,r⟩
  · exact Or.inl ⟨_,_,scale_neg ne r⟩
  exact Or.inr ⟨_,scale_pos ne r⟩

theorem Inventory.first (h : Inventory A) :
    ∃ t : Fin 5, t ≠ 0 ∧ inventory (scale t A) ∈ firsts := by
  rcases h with ⟨i,j,r⟩ | ⟨i,r⟩
  · have f : ∀ i j : Fin 5, ∃ t : Fin 5, t ≠ 0 ∧
        (Row.negative (t*i) (t*j)).listed firsts = true := by
      decide +kernel
    obtain ⟨w,ne,s⟩ := f i j
    refine ⟨w,ne,?_⟩
    rw [scale_neg ne r]
    exact Row.mem s
  have f : ∀ i : Fin 5, ∃ t : Fin 5, t ≠ 0 ∧ (Row.positive (t*i)).listed firsts = true := by
    decide +kernel
  obtain ⟨w,ne,s⟩ := f i
  refine ⟨w,ne,?_⟩
  rw [scale_pos ne r]
  exact Row.mem s

theorem Inventory.other (h : Inventory A) : inventory A ∈ others := by
  rcases h with ⟨i,j,r⟩ | ⟨i,r⟩
  · rw [r]
    exact Row.mem ((by decide +kernel : ∀ i j, (Row.negative i j).listed others = true) i j)
  rw [r]
  exact Row.mem ((by decide +kernel : ∀ i, (Row.positive i).listed others = true) i)

variable [Group G]

theorem column_scale (ne : t ≠ 0) (A B : G → Fin 5) (g : G) (i : Fin 5) :
    (columnRow (scale t A) (scale t B) g).get (t*i) = (columnRow A B g).get i := by
  simp only [get_columnRow,column,scale,← mul_sub,(bijective ne).injective.eq_iff]

theorem Rule.scale (h : Rule A B) (ne : t ≠ 0) : Rule (scale t A) (scale t B) := by
  intro g hg i
  obtain ⟨j,rfl⟩ := (bijective ne).surjective i
  have z : t * j = 0 ↔ j = 0 := by
    simpa using (bijective ne).injective.eq_iff (a := j) (b := 0)
  change (columnRow _ _ _).get (t*j) % 7 = if t*j = 0 then 0 else 2
  rw [column_scale ne,h g hg,if_congr z rfl rfl]

end ConductorDescent.Interval.Pentad
