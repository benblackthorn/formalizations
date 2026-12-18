module

public import ConductorDescent.Interval.Upper.OffsetPairs

/-!
# Counting ordered pairs away from ratios of full blocks
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

open SmallNorm

variable {m : ℕ} {D S T : Finset ℂ}

namespace Triple

private theorem right_nonzero (size : q * r = 143) : r ≠ 0 := by
  rintro rfl
  simp at size

theorem missing_code (hk : 0 < k) (qp : q.Prime) (choice : ∀ i,
    w.width i = q ∨ w.width i = r) (diff : q ≠ r) (size : q * r = 143)
    (base : ∀ i, w.tag i = 1) (root : z ^ r = 1) (ne : z ≠ 1)
    (away : z ∉ ratios (w.axis q)) {x : ℂ} (hx : x ∈ w.codes q) :
    powerCount q (x * z) w.whole = (w.indices r).card := by
  have mem := w.code_mem.mp hx
  have unit : x ^ r = 1 := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp mem
    rw [← pow_mul, size]
    exact base i
  have nz := letter_ne_zero (right_nonzero size) unit
  have absent : x * z ∉ w.codes q := by
    intro bad
    have eq : x * z / x = z := by rw [mul_comm, mul_div_cancel_right₀ _ nz]
    have different : x * z ≠ x := by
      intro same
      rw [same, div_self nz] at eq
      exact ne eq.symm
    exact away (mem_image.mpr ⟨(x * z, x),
      mem_offDiag.mpr ⟨w.code_mem.mp bad, mem, different⟩, eq⟩)
  rw [population hk qp choice diff size base (by rw [mul_pow, unit, root, one_mul]),
    Multiset.count_eq_zero.mpr absent, mul_zero, add_zero]

theorem whole_links (hk : 0 < k) (qp : q.Prime) (choice : ∀ i,
    w.width i = q ∨ w.width i = r) (diff : q ≠ r) (size : q * r = 143)
    (two : w.TwoPrimes) (base : ∀ i, w.tag i = 1) (root : z ^ r = 1) (ne : z ≠ 1)
    (away : z ∉ ratios (w.axis q)) :
    links q z w.whole w.whole =
      w.whole.card * (w.indices r).card + q * ((w.indices q).card * (w.indices r).card) := by
  have nz := letter_ne_zero (right_nonzero size) root
  have values : w.whole.map (fun x => powerCount q (x ^ q / z) w.whole) =
      w.whole.map (fun x => (w.indices r).card + q * (w.codes q).count (x ^ q / z)) := by
    apply Multiset.map_congr rfl
    intro x hx
    have unit : x ^ 143 = 1 := w.part_letters two base x hx
    exact population hk qp choice diff size base (by rw [div_pow, ← pow_mul, size, unit, root,
      div_one])
  have selected : (w.codes q).map (fun a => powerCount q (a * z) w.whole) =
      (w.codes q).map (fun _ => (w.indices r).card) :=
    Multiset.map_congr rfl fun _ hx => missing_code hk qp choice diff size base root ne away hx
  rw [links, values, Multiset.sum_map_add, Multiset.sum_map_mul_left, shifted_counts nz,
    selected]
  simp [Multiset.map_const', codes_size]

end Triple

end ConductorDescent.Interval.Upper
