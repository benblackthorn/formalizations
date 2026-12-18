module

public import ConductorDescent.SmallNorm.FibreCover

/-!
# Assigning the symbols to the ten sites

Distinct symbols from the inventory represent distinct letters.
Use this to recover the symbols and move a site carrying the
prescribed initial symbol to the start of the word.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

open Finset Boundary

universe u

variable {G : Type u} [Group G] [Fintype G] {e : Fin 10 ≃ G} {d : Bool}
  {k m : ℕ} {t : Fin 18} {H : ℕ → ℂ} {U : Fin 10 → ℂ} {W : Fin 10 → ℕ}

/-- A description of a row by its symbol at each site. -/
structure Encoding (k : ℕ) (t : Fin 18) (U : Fin 10 → ℂ)
    (W : Fin 10 → ℕ) (H : ℕ → ℂ) : Prop where
  bases : Bases k (seed t).groups H
  bag : univ.val.map W = shape t
  head : W 0 = (seed t).head
  value : ∀ i, U i = letter H (W i)

theorem Encoding.small (a : Encoding k t U W H) (i : Fin 10) : W i < 3 * (seed t).groups :=
  under t (by rw [← a.bag]; exact Multiset.mem_map_of_mem W (mem_univ i))

private theorem decode (b : Bases k m H) :
    ∃ g : ℂ → ℕ, ∀ i, i < 3 * m → g (letter H i) = i := by
  have pos := b.pos
  let : Nonempty (Fin (3 * m)) := ⟨⟨0, by omega⟩⟩
  let f (i : Fin (3 * m)) := letter H i.val
  have inj : Function.Injective f := by
    intro i j eq
    change letter H i.val = letter H j.val at eq
    have cubes := congrArg (· ^ 3) eq
    rw [letter_cube, letter_cube] at cubes
    have same := b.separate (i.val / 3) (j.val / 3) (by omega) (by omega) cubes
    rw [letter, letter, same] at eq
    have := prim.pow_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (mul_left_cancel₀ (b.ne (by omega)) eq)
    exact Fin.ext (by omega)
  exact ⟨fun z => (Function.invFun f z).val, fun i hi =>
    congrArg Fin.val (Function.leftInverse_invFun inj ⟨i, hi⟩)⟩

theorem encoding {A : G → ℂ} (c : Clock d e) (odd : Odd k) (p : Inventory k (rowBag A)) :
    ∃ x t W H, Encoding k t (based e x A) W H := by
  obtain ⟨t, H, b, form⟩ := fits odd p
  obtain ⟨g, inv⟩ := decode b
  have start : letter H (seed t).head ∈ rowBag A := by
    rw [form]
    exact Multiset.mem_map_of_mem _ (head_present t)
  obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp start
  let U := based e x A
  have bag : rowBag U = (shape t).map (letter H) := (based_bag e x A).trans form
  refine ⟨x, t, g ∘ U, H, b, ?_, ?_, ?_⟩
  · calc
      _ = (rowBag U).map g := (Multiset.map_map ..).symm
      _ = (shape t).map (g ∘ letter H) := by rw [bag, Multiset.map_map]
      _ = (shape t).map id := Multiset.map_congr rfl fun i hi => inv _ (under t hi)
      _ = _ := Multiset.map_id _
  · change g (A (x * e 0)) = _
    rw [c.one, mul_one, hx]
    exact inv _ (under t (head_present t))
  intro i
  have member : U i ∈ rowBag U := Multiset.mem_map_of_mem _ (mem_univ i)
  rw [bag] at member
  obtain ⟨j, hj, eq⟩ := Multiset.mem_map.mp member
  change U i = letter H (g (U i))
  rw [← eq, inv _ (under t hj)]

theorem Encoding.rename (a : Encoding k t U W H) {f : ℕ → ℕ} {K : ℕ → ℂ}
    (b : Bases k (seed t).groups K) (bag : (shape t).map f = shape t)
    (head : f (seed t).head = (seed t).head)
    (same : ∀ x, letter K (f x) = letter H x) :
    Encoding k t U (f ∘ W) K := by
  refine ⟨b, ?_, ?_, fun i => (a.value i).trans (same _).symm⟩
  · rw [← Multiset.map_map, a.bag, bag]
  rw [Function.comp_apply, a.head, head]

end ConductorDescent.SmallNorm.Time.Ten.Fibre
