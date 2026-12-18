module

public import ConductorDescent.Interval.Peak.Sizes

/-!
# Complete rectangles in the graph of occupied lags
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Rectangle

open scoped Pointwise

variable {K A B C D H J : Finset G} {m h : ℕ}

/-- The rows indexed by A contain every column indexed by B. -/
structure Box (K A B : Finset G) : Prop where
  left : A.Nonempty
  right : B.Nonempty
  edge : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → x⁻¹*y ∈ K

/-- A bound for the sum of the two lengths. -/
@[expose]
def Limit (K : Finset G) (m : ℕ) : Prop :=
  ∀ ⦃A B⦄, Box K A B → A.card + B.card ≤ m

/-- A complete rectangle attaining the upper bound m on the sum of side lengths. -/
structure Tight (K : Finset G) (m : ℕ) (A B : Finset G) : Prop extends Box K A B where
  bound : Limit K m
  size : A.card + B.card = m

omit [Fintype G] in
theorem Box.flip (b : Box K A B) : Box K⁻¹ B A :=
  ⟨b.right,b.left,fun _ y _ x => mem_inv.mpr ⟨_,b.edge x y,by rw [mul_inv_rev,inv_inv]⟩⟩

omit [Fintype G] in
theorem Limit.flip (u : Limit K m) : Limit K⁻¹ m := by
  intro A B b
  have e := b.flip
  rw [inv_inv] at e
  rw [add_comm]
  exact u e

omit [Fintype G] in
theorem Tight.flip (b : Tight K m A B) : Tight K⁻¹ m B A :=
  ⟨b.toBox.flip,b.bound.flip,(add_comm _ _).trans b.size⟩

omit [Fintype G] in
theorem Box.shift (b : Box K A B) (t : G) : Box K ({t} * A) ({t} * B) := by
  refine ⟨(singleton_nonempty _).mul b.left,(singleton_nonempty _).mul b.right,?_⟩
  intro x hx y hy
  obtain ⟨u,hu,w,hw,rfl⟩ := mem_mul.mp hx
  obtain ⟨v,hv,z,hz,rfl⟩ := mem_mul.mp hy
  rw [mem_singleton] at hu hv
  simpa only [hu,hv,mul_inv_rev,mul_assoc,inv_mul_cancel_left] using b.edge hw hz

omit [Fintype G] in
theorem Tight.shift (b : Tight K m A B) (t : G) : Tight K m ({t}*A) ({t}*B) :=
  ⟨b.toBox.shift t,b.bound,by rw [card_singleton_mul,card_singleton_mul,b.size]⟩

omit [Fintype G] in
theorem Tight.close (b : Tight K m A B) {x : G}
    (e : ∀ ⦃y⦄, y ∈ B → x⁻¹*y ∈ K) : x ∈ A := by
  by_contra bad
  have big : Box K (insert x A) B := by
    refine ⟨insert_nonempty _ _,b.right,?_⟩
    intro z hz y hy
    rcases mem_insert.mp hz with rfl|h
    · exact e hy
    exact b.edge h hy
  have le := b.bound big
  rw [card_insert_of_notMem bad] at le
  have := b.size
  omega

omit [Fintype G] in
theorem Tight.close' (b : Tight K m A B) {y : G}
    (e : ∀ ⦃x⦄, x ∈ A → x⁻¹*y ∈ K) : y ∈ B :=
  b.flip.close fun _ h => mem_inv.mpr ⟨_,e h,by rw [mul_inv_rev,inv_inv]⟩

omit [Fintype G] in
theorem Tight.same (b : Tight K m A B) (d : Tight K m C B) : A = C :=
  Subset.antisymm (fun _ hx => d.close fun _ hy => b.edge hx hy)
    (fun _ hx => b.close fun _ hy => d.edge hx hy)

omit [Fintype G] in
theorem Tight.same' (b : Tight K m A B) (d : Tight K m A D) : B = D :=
  b.flip.same d.flip

end Rectangle

end ConductorDescent.Interval.Peak
