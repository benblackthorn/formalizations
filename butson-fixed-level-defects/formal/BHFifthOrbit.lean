module

public import BHFifthStatement

import BHP12FamilyAction

/-! Fixed modes at the first power can be counted with one representative
per orbit. The image is the actual finite monoid of words, not a list
in which the same permutation can appear more than once. -/

public section

namespace Butson.Fifth.Orbit

open DirectionLaw DirectionLaw.Optimizer DirectionLaw.Optimizer.Monomial
open DirectionLaw.Exceptional.PowerTrace
local notation "Z" => ZMod 5

noncomputable section

/-- A collection of mode maps. -/
abbrev Actions := Set (Address → Address)

/-- A word carries the first address to the second. -/
@[expose] def Reach (S : Actions) (x y : Address) : Prop := ∃ f ∈ S, f x = y

/-- The finite permutation monoid hypotheses used for double counting. -/
structure Closed (S : Actions) : Prop where
  /-- The neutral map belongs to the collection. -/
  unit : id ∈ S
  /-- Concatenation preserves membership. -/
  comp : ∀ {f g}, f ∈ S → g ∈ S → f ∘ g ∈ S
  /-- Every transformation acts surjectively. -/
  onto : ∀ {f}, f ∈ S → Function.Surjective f

variable {S : Actions} {x y z : Address}

private def precompose (H : Closed S) (g : ↥S) : Equiv.Perm ↥S := by
  let a := fun f : ↥S => (⟨f.val ∘ g.val, H.comp f.property g.property⟩ : ↥S)
  refine Equiv.ofBijective a ((Nat.bijective_iff_injective_and_card _).2 ⟨?_, rfl⟩)
  intro u v e
  apply Subtype.ext
  funext t
  obtain ⟨s,rfl⟩ := H.onto g.property t
  exact congrFun (congrArg Subtype.val e) s

/-- The empty word fixes every address. -/
theorem Closed.refl (H : Closed S) (a : Address) : Reach S a a := ⟨id,H.unit,rfl⟩

/-- Each reachability witness can be reversed by another word. -/
theorem Closed.symm (H : Closed S) (h : Reach S x y) : Reach S y x := by
  obtain ⟨g,hg,rfl⟩ := h
  obtain ⟨f,hf⟩ := (precompose H ⟨g,hg⟩).surjective ⟨id, H.unit⟩
  exact ⟨f.val, f.property, congrFun (congrArg Subtype.val hf) x⟩

/-- Concatenate two reachability witnesses. -/
theorem Closed.trans (H : Closed S) (h : Reach S x y) (k : Reach S y z) :
    Reach S x z := by
  obtain ⟨g,hg,rfl⟩ := h
  obtain ⟨f,hf,rfl⟩ := k
  exact ⟨_, H.comp hf hg, rfl⟩

/-- Representatives in the original space of mode labels. -/
structure Roots (S : Actions) (I : Type) where
  /-- Address at the chosen representative. -/
  point : I → Address
  /-- Every address can be taken to a representative. -/
  cover : ∀ x, ∃ i, Reach S x (point i)
  /-- Distinct representatives lie in disjoint orbits. -/
  apart : ∀ i j, Reach S (point i) (point j) → i = j

private theorem one_address {I : Type} [Fintype I] [Fintype ↥S] (H : Closed S)
    (r : Roots S I) (a : Address) :
    (∑ g : ↥S, if g.val a = a then 1 else 0 : ℕ) =
      ∑ i : I, ∑ g : ↥S, if g.val (r.point i) = a then 1 else 0 := by
  obtain ⟨i,f,hf,ha⟩ := r.cover a
  rw [Finset.sum_eq_single i]
  · exact (Equiv.sum_comp (precompose H ⟨f,hf⟩)
      (fun g : ↥S => if g.val a = a then 1 else 0)).symm.trans (by
        apply Finset.sum_congr rfl
        intro g _
        change (if g.val (f a) = a then 1 else 0) = _
        rw [ha])
  · intro j _ ne
    apply Finset.sum_eq_zero
    intro g _
    apply ite_eq_right
    intro e
    exact ne (r.apart j i (H.trans ⟨g.val,g.property,e⟩ ⟨f,hf,ha⟩))
  · exact fun h => False.elim (h (Finset.mem_univ i))

/-- Count the unweighted fixed-letter trace from a complete orbit transversal. -/
theorem from_roots {I : Type} [Finite I] (H : Closed S) (r : Roots S I) :
    mass S 1 / (Nat.card ↥S : ℝ) = Nat.card I := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite ↥S
  have e : (∑ g : ↥S, hits g.val) = Fintype.card I * Fintype.card ↥S := by
    have hit (g : ↥S) :
        hits g.val = (∑ a : Address, if g.val a = a then 1 else 0 : ℕ) := by
      simp only [Finset.sum_boole, Nat.cast_id]
      rfl
    simp only [hit]
    rw [Finset.sum_comm]
    simp only [one_address H r]
    rw [Finset.sum_comm]
    have part (i : I) :
        (∑ a : Address, ∑ g : ↥S, if g.val (r.point i) = a then 1 else 0 : ℕ) =
          Fintype.card ↥S := by
      rw [Finset.sum_comm]
      simp
    simp only [part, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have h : 0 < Fintype.card ↥S := Fintype.card_pos_iff.mpr ⟨⟨id, H.unit⟩⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply (div_eq_iff (show (Fintype.card ↥S : ℝ) ≠ 0 by positivity)).2
  change (∑ g : ↥S, (hits g.val : ℝ) ^ 1) = _
  simp only [pow_one, ← Nat.cast_sum, e, Nat.cast_mul]

/-- Physical permutation updates of the five row blocks. -/
theorem act_bijective (π : Family 5) (u : Zˣ) : Function.Bijective (act π u) := by
  have e := FamilyRates.action_forward π u
  exact (show Function.Bijective (FamilyRates.action π u) from
    (FamilyRates.action π u).bijective) |> fun h => e ▸ h

/-- Cyclic words form a finite permutation monoid. -/
theorem cycle (π : Family 5) : Closed (powers π) := by
  refine ⟨⟨0,rfl⟩, ?_, ?_⟩
  · rintro _ _ ⟨n,rfl⟩ ⟨m,rfl⟩
    exact ⟨n+m, Function.iterate_add _ _ _⟩
  · rintro _ ⟨n,rfl⟩
    exact (act_bijective π 1).2.iterate n

/-- All clock words form a finite permutation monoid. -/
theorem all (π : Family 5) : Closed (image π) := by
  refine ⟨⟨[],rfl⟩, ?_, ?_⟩
  · rintro _ _ ⟨xs,rfl⟩ ⟨ys,rfl⟩
    refine ⟨xs ++ ys, ?_⟩
    induction xs with
    | nil => rfl
    | cons w xs ih => simp only [List.cons_append, word, ih]; rfl
  · rintro _ ⟨xs,rfl⟩
    induction xs with
    | nil => exact Function.surjective_id
    | cons w xs ih => exact (act_bijective π (Modes.Quintic.physicalUnit w)).2.comp ih

end

end Butson.Fifth.Orbit
