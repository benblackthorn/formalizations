module

public import ConductorDescent.Further.AtFortyFour.Masks.Deficiency
import ConductorDescent.Further.AtFortyFour.Fibres.Short

/-!
# Labelling the occupied fibres

An occupied fibre is specified by its colour and the translate of
the six-set. In a vanishing sign row, like translates must cancel.
-/

public section

namespace ConductorDescent.FortyFour

/-- A ternary tag for each fibre, zero for an empty fibre and otherwise its mask colour. -/
abbrev Tags := I → ZMod 3

/-- The two masks are determined by the fibre tags and the origins of their six-set translates. -/
@[expose]
def Fits (m : Masks) (u : Tags) (v : I → J) : Prop :=
  ∀ a c, m a c = if u c = colour a then translate (v c) else 0

/-- Both nonzero tags occur among the four fibres. -/
abbrev Both (u : Tags) := ∀ a, ∃ c, u c = colour a

/-- The signed tags in row `i` sum to zero modulo three separately for each occupied origin. -/
abbrev Balance {α : Type} [DecidableEq α] (u : Tags) (v : I → α) (i : I) :=
  ∀ c, u c ≠ 0 → row (fun d => if v d = v c then u d else 0) i = 0

/-- The indicator of those fibres tagged by the second mask. -/
@[expose]
def secondTag (u : Tags) (c : I) : ZMod 3 := if u c = 2 then 1 else 0

/-- If there is an empty fibre a lone zero row must also annihilate
the second colour on its own. -/
abbrev Needed {α : Type} [DecidableEq α] (u : Tags) (v : I → α) :=
  Both u ∧ ∃ i, Balance u v i ∧
    ((∀ c, u c ≠ 0) ∨ (∃ j, j ≠ i ∧ Balance u v j) ∨ Balance (secondTag u) v i)

variable {G : Type*} [Fintype G] [CommGroup G] {k : Bool} {n : ℕ}
    {H : Higher 3 n G} {f : Chart k G} {w : Frequency} {u : Tags} {v : I → J}

theorem label_fibres (cl : Classified (f.masks H)) :
    ∃ u v, Fits (f.masks H) u v := by
  have each (c : I) : ∃ b j, ∀ a, f.masks H a c =
      if b = colour a then translate j else 0 := by
    by_cases p : f.masks H true c = 0
    · by_cases m : f.masks H false c = 0
      · refine ⟨0,0,?_⟩
        intro a
        cases a <;> simp +decide [p,m]
      obtain ⟨j, hj⟩ := (cl false c).resolve_left m
      refine ⟨2,j,?_⟩
      intro a
      cases a <;> simp +decide [p,hj]
    obtain ⟨j, hj⟩ := (cl true c).resolve_left p
    have m : f.masks H false c = 0 := split_fibres cl true c p
    refine ⟨1,j,?_⟩
    intro a
    cases a <;> simp +decide [m,hj]
  choose u v h using each
  exact ⟨u, v, fun a c => h c a⟩

namespace Fits

theorem both (e : Fits (f.masks H) u v) : Both u := by
  intro a
  obtain ⟨c, hc⟩ := (f.genuine H).nonempty a
  exact ⟨c, by_contra fun ne => hc ((e a c).trans (ite_eq_right ne))⟩

theorem word (e : Fits (f.masks H) u v) (c : I) (j : J) :
    (code H f c j : ZMod 3) = if j-v c ∈ six then u c else 0 := by
  have eq (a : Bool) : (code H f c j : ZMod 3) = colour a ↔
      (if j-v c ∈ six then u c else 0) = colour a := by
    rw [← hit_iff, e, ite_apply]
    by_cases b : u c = colour a <;> by_cases t : j-v c ∈ six <;>
      simp [b, t, translate, Ne.symm (colour_ne a)]
  have all : ∀ x y : ZMod 3, (∀ a, x = colour a ↔ y = colour a) → x = y := by decide
  exact all _ _ eq

theorem weight (e : Fits (f.masks H) u v) (hw : w.Kills) (a : Bool) (c : I) :
    weights w H f a c = if u c = colour a then w.wave (-v c) else 0 := by
  by_cases hit : u c = colour a
  · rw [ite_eq_left hit]
    exact weights_value hw ((e a c).trans (ite_eq_left hit))
  rw [ite_eq_right hit]
  exact weights_empty ((e a c).trans (ite_eq_right hit))

private theorem signed (e : Fits (f.masks H) u v) (hw : w.Kills) :
    weights w H f true - weights w H f false = fun c => embed (u c) * w.wave (-v c) := by
  funext c
  rw [Pi.sub_apply, e.weight hw, e.weight hw]
  have neg : embed 2 = -1 := by
    rw [show (2 : ZMod 3) = -1 by decide, map_neg, map_one]
  rcases (by decide : ∀ b : ZMod 3, b = 0 ∨ b = 1 ∨ b = 2) (u c) with h | h | h <;>
    simp +decide [h, colour, neg]

private theorem balance_of_row {t : Tags} {i : I} (hw : w.Kills)
    (h : row (fun c => embed (t c) * w.wave (-v c)) i = 0) :
    Balance t v i := by
  intro c _
  simpa only [neg_inj] using short_relation w hw (fun d => -v d) t i h c

theorem necessary (e : Fits (f.masks H) u v) (cl : Classified (f.masks H)) : Needed u v := by
  obtain ⟨w, hw⟩ := Frequency.chosen
  obtain ⟨x,y,z,ker⟩ := has_kernel cl hw
  have dis := disjoint_colours cl
  obtain ⟨i, zero⟩ := ker.deficiency dis
  have eq := e.signed hw
  rw [eq] at zero
  refine ⟨e.both, i, balance_of_row hw zero, ?_⟩
  by_cases full : ∀ c, u c ≠ 0
  · exact Or.inl full
  push Not at full
  obtain ⟨j, hj⟩ := full
  right
  apply or_iff_not_imp_left.mpr
  intro unique
  have only (t) (h : row (weights w H f true - weights w H f false) t = 0) : t = i := by
    rw [eq] at h
    exact by_contra fun ne => unique ⟨t, ne, balance_of_row hw h⟩
  have empty : f.masks H true j = 0 ∧ f.masks H false j = 0 := by
    rw [e true j, e false j, hj]
    simp +decide
  have nz : row (weights w H f false) i = 0 :=
    by_contra (ker.lone dis j empty i only)
  have emb : weights w H f false = fun c => embed (secondTag u c) * w.wave (-v c) := by
    funext c
    rw [e.weight hw]
    simp [secondTag, colour, apply_ite embed, ite_mul]
  rw [emb] at nz
  exact balance_of_row hw nz

end Fits

end ConductorDescent.FortyFour
