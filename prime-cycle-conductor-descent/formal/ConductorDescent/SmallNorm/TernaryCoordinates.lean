module

public import ConductorDescent.SmallNorm.TernaryReading
public import ConductorDescent.SmallNorm.TernaryNormalization
import ConductorDescent.Interval.Realization

/-!
# Anchoring the eleven occurrences

Place the first two occurrences at times zero and one. They may
be equal as symbols. The remaining occurrences still carry their
indices, so changing the names of repeated symbols acts by an
ordinary permutation of eleven positions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary Finset ConductorDescent.Interval

universe u

variable {n v : ℕ} {i : Fin 11} {p g : Equiv.Perm (Fin 11)}

/-- Symbol of a numbered occurrence before the fifth-root assignment. -/
@[expose]
def label (n : ℕ) (i : Fin 11) := (template n)[i.val]?.getD 0

theorem label_mem (hn : n < 60) (j : Fin 11) : label n j ∈ template n := by
  have lt : j.val < (template n).length := by rw [template_length hn]; exact j.isLt
  rw [label, List.getElem?_eq_getElem lt]
  exact List.getElem_mem lt

theorem label_list (hn : n < 60) : (List.finRange 11).map (label n) = template n := by
  rw [← List.ofFn_eq_map]
  apply List.ext_getElem
  · rw [List.length_ofFn, template_length hn]
  intro j hj hk
  rw [List.getElem_ofFn, label, List.getElem?_eq_getElem hk]
  rfl

theorem label_exists (hn : n < 60) {x : ℕ} (hx : x ∈ template n) :
    ∃ i, label n i = x := by
  rw [← label_list hn, List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  exact ⟨_, rfl⟩

variable {G : Type u} [Group G] [Fintype G] {A : G → ℂ}

/-- An anchored reading of the ordered occurrences of a projected row. -/
structure Position (A : G → ℂ) (n : ℕ) (p : Equiv.Perm (Fin 11)) : Prop where
  zero : p 0 = 0
  one : p 1 = 1
  frame : ∃ x e z w H J, Clock e ∧ IsPrimitiveRoot z 5 ∧ IsPrimitiveRoot w 3 ∧
    Distinct (template n) H ∧ ∀ i, fromSite e x A (reading i) = chart z w H J (label n (p i))

theorem position (size : Fintype.card G = 11) (hn : n < 60)
    (f : Frame (template n) (rowBag A)) : ∃ p, Position A n p := by
  obtain ⟨z, w, H, J, hz, hw, h, eq⟩ := f
  let addr := chart z w H J ∘ label n
  have same : rowBag addr = rowBag A := by
    rw [← eq, rowBag, val_univ_fin, ← label_list hn, ← Multiset.map_coe, Multiset.map_map]
  obtain ⟨u, hu⟩ := match_bags same
  have ne : u 0 ≠ u 1 := u.injective.ne (by decide)
  obtain ⟨e, c, one⟩ := anchored size ne
  let p := ((reading.trans e).trans (Equiv.mulLeft (u 0))).trans u.symm
  have ep (i : Fin 11) : u (p i) = u 0 * e (reading i) := by simp [p]
  exact ⟨p, u.injective (by rw [ep, show reading 0 = 0 from rfl, c.zero, mul_one]),
    u.injective (by rw [ep, show reading 1 = 1 from rfl, one]),
    u 0, e, z, w, H, J, c, hz, hw, h, fun i => (congrArg A (ep i).symm).trans (hu _)⟩

/-- A change of names, with the action on the anchors specified separately. -/
structure Symmetry (n v : ℕ) (g : Equiv.Perm (Fin 11)) : Prop where
  origins : different v = true
  value : ∀ i, move v (label n (g i)) = label n i

theorem Symmetry.included (hn : n < 60) (s : Symmetry n v g) :
    ∀ x ∈ template n, move v x ∈ template n := by
  intro a ha
  obtain ⟨j, rfl⟩ := label_exists hn ha
  obtain ⟨i, rfl⟩ := g.surjective j
  rw [s.value]
  exact label_mem hn i

omit [Fintype G] in
theorem Position.relabel (pos : Position A n p) (hn : n < 60) (s : Symmetry n v g)
    (a : g 0 = 0) (b : g 1 = 1) : Position A n (p.trans g) := by
  obtain ⟨x, e, z, w, H, J, c, hz, hw, h, eq⟩ := pos.frame
  refine ⟨by simp [pos.zero, a], by simp [pos.one, b],
    x, e, z, _, _, newOrder J v, c, hz, move_root hw v,
    move_distinct hw s.origins h (template_small hn) (s.included hn), ?_⟩
  intro i
  rw [eq, Equiv.trans_apply, ← move_symbol hw, s.value]

omit [Fintype G] in
theorem Position.reverse (pos : Position A n p) (hn : n < 60) (s : Symmetry n v g)
    (a : g 0 = 1) (b : g 1 = 0) : Position A n ((reflect.trans p).trans g) := by
  obtain ⟨x, e, z, w, H, J, c, hz, hw, h, eq⟩ := pos.frame
  refine ⟨by simp [show reflect 0 = 1 from rfl, pos.one, b],
    by simp [show reflect 1 = 0 from rfl, pos.zero, a],
    x * e 1, _, z, _, _, newOrder J v, c.reverse, hz, move_root hw v,
    move_distinct hw s.origins h (template_small hn) (s.included hn), ?_⟩
  intro i
  rw [c.read_reverse, eq, Equiv.trans_apply, Equiv.trans_apply, ← move_symbol hw, s.value]

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
