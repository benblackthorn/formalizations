module

public import Order25OrbitStabilizer
import Mathlib.Data.Fintype.Card

public section

/- Self-moves fixing the columns act by pullback. The column phase is the negative of the
projective row displacement. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer

variable {A : Table} {m : Move}

theorem actor_shift (h : Reads m A A) (cols : m.cols = Equiv.refl Site)
    (a d i j : Site) :
    N A a d (m.rows i) j = N A a d i j + (-m.g j - (-m.g d)) := by
  have raw (x y : Site) : A x y = A (m.rows x) y + m.f x + m.g y := by
    have e := h x y
    rw [cols] at e
    exact e
  unfold N
  rw [raw i j, raw i d]
  ring

theorem actor_base (h : Reads m A A) (cols : m.cols = Equiv.refl Site)
    (a d j : Site) : N A a d (m.rows a) j = -m.g j - (-m.g d) := by
  rw [actor_shift h cols]
  simp only [N, sub_self, zero_add]

theorem actor_carries (h : Reads m A A) (cols : m.cols = Equiv.refl Site)
    (a d : Site) : Carries A a d (m.rows a) := by
  intro i
  refine ⟨m.rows i, ?_⟩
  intro j
  rw [actor_shift h cols a d i j, actor_base h cols a d j]

/-- Produce the literal permutation and both phases from a chosen original
    row b. Distinctness is used to turn the row partners into a permutation
    and to identify its action on the base row. -/
theorem make_actor (a d b : Site) (step : Carries A a d b)
    (sep : Function.Injective (fun i => cls (A i))) :
    ∃ m : Move, Reads m A A ∧ m.cols = Equiv.refl Site ∧ m.rows a = b ∧
      (∀ i, m.f i = A i d - A (m.rows i) d) ∧ ∀ j, m.g j = -N A a d b j := by
  have injN : Function.Injective (N A a d) := by
    intro i k e
    apply sep
    apply (class_at (A i) (A k) d).mpr
    intro j
    calc
      _ = N A a d i j + (A a j - A a d) := by unfold N; ring
      _ = _ := by rw [e]; unfold N; ring
  let p (i : Site) := Classical.choose (step i)
  have edge (i j : Site) : N A a d (p i) j = N A a d i j + N A a d b j :=
    Classical.choose_spec (step i) j
  have inject : Function.Injective p := by
    intro i k eq
    apply injN
    funext j
    calc
      _ = N A a d (p i) j - N A a d b j := by rw [edge i j]; ring
      _ = _ := by rw [eq, edge k j]; ring
  have onto : Function.Surjective p := Finite.injective_iff_surjective.mp inject
  let back (k : Site) := Classical.choose (onto k)
  have right (k : Site) : p (back k) = k := Classical.choose_spec (onto k)
  let σ : Equiv.Perm Site :=
    { toFun := p, invFun := back, left_inv := fun i => inject (right (p i)),
      right_inv := right }
  have base : p a = b := by
    apply injN
    funext j
    rw [edge a j]
    simp only [N, sub_self, zero_add]
  refine ⟨⟨σ, Equiv.refl Site, fun i => A i d - A (p i) d, fun j => -N A a d b j⟩,
    ?_, rfl, base, fun _ => rfl, fun _ => rfl⟩
  intro i j
  change A i j = A (p i) j + (A i d - A (p i) d) + (-N A a d b j)
  calc
    _ = N A a d (p i) j - N A a d b j + (A a j - A a d) + A i d := by
      rw [edge i j]
      unfold N
      ring
    _ = _ := by unfold N; ring

theorem actor_iff (A : Table) (a : Site)
    (sep : Function.Injective (fun i => cls (A i))) :
    HasTranslation A ↔
      ∃ m : Move, Reads m A A ∧ m.cols = Equiv.refl Site ∧ m.rows a ≠ a := by
  rw [recognize A a a, distinct_chart A a a sep]
  constructor
  · intro h
    obtain ⟨b,ne,step⟩ := h
    obtain ⟨m,hm,cols,base,_⟩ := make_actor a a b step sep
    exact ⟨m,hm,cols,fun e => ne (base.symm.trans e)⟩
  · intro h
    obtain ⟨m,hm,cols,ne⟩ := h
    exact ⟨m.rows a, ne, actor_carries hm cols a a⟩

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer
