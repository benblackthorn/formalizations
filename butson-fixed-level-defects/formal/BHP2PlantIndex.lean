module

public import BHP2OrbitIndex
public import BHMainPlantPath
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

public section

namespace BHP2Finite
open BHMain.Plant

private theorem cyclic_cover {G Ω R : Type*} [Group G]
    (act : G → Ω → Ω) (left : ∀ g h z, act (g * h) z = act g (act h z))
    (unit : ∀ z, act 1 z = z) (base : R → Ω) (a : G)
    (up : ∀ i, ∃ j, act a (base i) = base j)
    (down : ∀ i, ∃ j, act (a⁻¹) (base i) = base j)
    (i : R) (c : Subgroup.zpowers a) : ∃ j, act (c : G) (base i) = base j := by
  let ok := fun g : G => ∀ i, ∃ j, act g (base i) = base j
  have mul {g h : G} (hg : ok g) (hh : ok h) : ok (g*h) := by
    intro k
    obtain ⟨b, hb⟩ := hh k
    obtain ⟨d, hd⟩ := hg b
    exact ⟨d, by rw [left, hb, hd]⟩
  have one : ok 1 := fun k => ⟨k, unit _⟩
  let K : Subgroup G :=
    { carrier := {g | ok g ∧ ok g⁻¹}
      one_mem' := ⟨one, by rw [inv_one]; exact one⟩
      mul_mem' := by
        intro g h hg hh
        exact ⟨mul hg.1 hh.1, by rw [mul_inv_rev]; exact mul hh.2 hg.2⟩
      inv_mem' := by
        intro g hg
        exact ⟨hg.2, by rw [inv_inv]; exact hg.1⟩ }
  have into : Subgroup.zpowers a ≤ K := Subgroup.zpowers_le.mpr ⟨up, down⟩
  have pair : ok (c : G) ∧ ok ((c : G)⁻¹) := into c.property
  exact pair.1 i

/-- Only the two stated generators need a site readback. -/
theorem index_of_plan {m B : ℕ} [NeZero m] {D : Type}
    {P : Family m D} {e : Vec m D} {T : ℕ → Vec m D} {u v : ZMod m}
    (h : Plan P e T v (m * B)) (uv : u * v = 1)
    {G : Type*} [Group G] [Finite G] (act : G → Site m D → Site m D)
    (left : ∀ g k z, act (g*k) z = act g (act k z)) (unit : ∀ z, act 1 z = z)
    (a b : G) (first : ∀ z, act a z = step P 1 1 z)
    (escape : ∀ z, act b z = step P u v z) :
    B < (Subgroup.zpowers a).index := by
  have advance (i : ZMod m) : act a (seed e i) = seed e (i+1) :=
    (first _).trans (short h i)
  have up : ∀ i, ∃ j, act a (seed e i) = seed e j := fun i => ⟨_, advance i⟩
  have down : ∀ i, ∃ j, act (a⁻¹) (seed e i) = seed e j := by
    intro i
    have prev := advance (i-1)
    rw [sub_add_cancel] at prev
    refine ⟨i-1, ?_⟩
    rw [← prev, ← left, inv_mul_cancel, unit]
  have hits (l : ℕ) :
      ∃ g, act g (seed e 0) = walk P (step P u v (seed e 0)) l := by
    induction l with
    | zero => exact ⟨b, by rw [walk, escape]⟩
    | succ l ih =>
      obtain ⟨g, hg⟩ := ih
      exact ⟨a*g, by rw [walk, left, hg, first]⟩
  have size : Nat.card (ZMod m) = m := by rw [Nat.card_eq_fintype_card, ZMod.card]
  exact plant_index (Subgroup.zpowers a) act left (seed e 0) (seed e)
    (cyclic_cover act left unit (seed e) a up down 0) size
    (fun j : Fin (m*B+1) => walk P (step P u v (seed e 0)) j.val)
    (path_injective h uv) (fun j => hits j.val)

end BHP2Finite
