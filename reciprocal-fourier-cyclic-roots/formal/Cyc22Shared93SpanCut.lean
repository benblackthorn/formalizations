module

public import Cyc22Shared93SpanClaim

public section

open scoped BigOperators

namespace Cyc22.Shared93.Change

variable {I J F : Type} [DecidableEq I] [Field F]

/-- Pivot multiple of one entry minus the corresponding cross product. -/
@[expose] def peel (A : I → J → F) (p : I) (t : J) (i : I) (j : J) : F :=
  A p t * A i j - A i t * A p j

/-- Replacement of a coefficient at the pivot row. -/
@[expose] def putAt (p : I) (c : F) (v : I → F) (i : I) := if i = p then c else v i

theorem mix_insert (s : Finset I) {p : I} (hp : p ∉ s) (A : I → J → F)
    (v : I → F) (j : J) :
    mix (insert p s) A v j = v p*A p j + mix s A v j := by
  unfold mix
  rw [Finset.sum_insert hp]

theorem combine (s : Finset I) {p : I} (hp : p ∉ s) (A : I → J → F)
    (c : F) (v : I → F) (j : J) :
    mix (insert p s) A (putAt p c v) j = c*A p j + mix s A v j := by
  rw [mix_insert s hp, show putAt p c v p = c by simp [putAt]]
  congr 1
  unfold mix
  apply Finset.sum_congr rfl
  intro i hi
  have ne : i ≠ p := fun h => hp (h ▸ hi)
  simp [putAt, ne]

omit [DecidableEq I] in
theorem mix_scale (s : Finset I) (A : I → J → F) (d : F) (v : I → F) (j : J) :
    mix s A (fun i => d*v i) j = d * mix s A v j := by
  unfold mix
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc]

omit [DecidableEq I] in
theorem peeled (s : Finset I) (p : I) (t : J) (A : I → J → F)
    (v : I → F) (j : J) :
    mix s (peel A p t) v j = A p t * mix s A v j - mix s A v t * A p j := by
  unfold mix
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold peel
  ring

theorem pivot {s : Finset I} {p : I} (hp : p ∉ s) {A : I → J → F}
    (h : free (insert p s) A) : ∃ t, A p t ≠ 0 := by
  by_contra bad
  have kill (j : J) : A p j = 0 := by
    by_contra ne
    exact bad ⟨j, ne⟩
  have zero (j : J) : mix (insert p s) A (putAt p 1 (fun _ => 0)) j = 0 := by
    rw [combine s hp]
    simp [kill, mix]
  have impossible := h _ zero p (Finset.mem_insert_self _ _)
  simp [putAt] at impossible

theorem free_peel {s : Finset I} {p : I} (hp : p ∉ s) {A : I → J → F}
    (h : free (insert p s) A) (t : J) (ht : A p t ≠ 0) :
    free s (peel A p t) := by
  intro v hv i hi
  have kills (j : J) : mix (insert p s) A
      (putAt p (-(mix s A v t)) (fun k => A p t * v k)) j = 0 := by
    rw [combine s hp, mix_scale]
    calc
      _ = A p t * mix s A v j - mix s A v t * A p j := by ring
      _ = 0 := by rw [← peeled, hv]
  have z := h _ kills i (Finset.mem_insert.mpr (Or.inr hi))
  have ne : i ≠ p := fun e => hp (e ▸ hi)
  rw [putAt, ite_eq_right ne] at z
  exact (mul_eq_zero.mp z).resolve_left ht

theorem free_insert {s : Finset I} {p : I} (hp : p ∉ s) {A : I → J → F}
    (t : J) (ht : A p t ≠ 0) (h : free s (peel A p t)) :
    free (insert p s) A := by
  intro v hv
  have eq (j : J) : mix s A v j = -(v p*A p j) := by
    have w := hv j
    rw [mix_insert s hp] at w
    calc
      _ = (v p*A p j + mix s A v j) - (v p*A p j) := by ring
      _ = _ := by rw [w, zero_sub]
  have kills (j : J) : mix s (peel A p t) v j = 0 := by
    rw [peeled, eq, eq]
    ring
  have left := h v kills
  have z : mix s A v t = 0 := by
    unfold mix
    apply Finset.sum_eq_zero
    intro i hi
    rw [left i hi, zero_mul]
  have all := hv t
  rw [mix_insert s hp, z, add_zero] at all
  intro i hi
  rcases Finset.mem_insert.mp hi with e|m
  · subst i
    exact (mul_eq_zero.mp all).resolve_right ht
  · exact left i m

end Cyc22.Shared93.Change
