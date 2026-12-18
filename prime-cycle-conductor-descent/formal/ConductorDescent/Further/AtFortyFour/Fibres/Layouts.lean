module

public import ConductorDescent.Further.AtFortyFour.Fibres.Motions

/-!
# Ten layouts for the next digit

After the two origins have been fixed, only the two labels and the
choice of origin in each fibre remain. In the cyclic group seven
layouts suffice. The Klein group needs the first three.
-/

public section

namespace ConductorDescent.FortyFour

/-- An index for the seven cyclic layouts. The first three also represent the Klein layouts. -/
abbrev Case := Fin 7

/-- The four mask labels for a layout, with entries one and two representing the two colours. -/
@[expose]
def signs (p : Case) : Tags :=
  if p.val < 4 then ![2,2,1,1] else ![2,1,2,1]

/-- The four origin bits for a layout, with true indicating a translate by one. -/
@[expose]
def shifts (p : Case) : Route :=
  match p with
  | 0 => ![true,true,false,false]
  | 1 => ![false,false,false,false]
  | 2 => ![true,false,false,true]
  | 3 => ![true,false,true,false]
  | 4 => ![true,false,false,true]
  | 5 => ![true,false,true,false]
  | 6 => ![false,false,false,false]

/-- The layout index is among those used for the selected group of order four. -/
abbrev Used (k : Bool) (p : Case) := k = true ∨ p.val < 3

/-- Negate the first digit exactly when exchanging mask colours. -/
def adjust (b : Bool) (x : ZMod 3) : ZMod 3 := if b then -x else x

/-- An allowed affine permutation and optional colour exchange give one of the listed layouts. -/
abbrev HasLayout (k : Bool) (u : Tags) (z : Route) :=
  ∃ (t : I) (a : Direction), Allowed k a ∧ ∃ (p : Case), Used k p ∧
    ∃ (b : Bool), ∀ c, adjust b (u (permute k t a c)) = signs p c ∧
      z (permute k t a c) = shifts p c

private instance decReduced (u : Tags) (z : Route) : Decidable (Reduced u z) := by
  unfold Reduced
  infer_instance

private instance decLayout (k : Bool) (u : Tags) (z : Route) : Decidable (HasLayout k u z) := by
  unfold HasLayout
  infer_instance

private theorem cover (k : Bool) (u : Tags) (z : Route) (h : Reduced u z)
    (both : ¬SingleTags u) : HasLayout k u z := by
  have all : ∀ (a b c d : ZMod 3) (e f g i : Bool),
      Reduced ![a,b,c,d] ![e,f,g,i] → ¬SingleTags ![a,b,c,d] →
      ∀ l, HasLayout l ![a,b,c,d] ![e,f,g,i] := by decide +kernel
  have eu : ![u 0,u 1,u 2,u 3] = u := by funext c; fin_cases c <;> rfl
  have ez : ![z 0,z 1,z 2,z 3] = z := by funext c; fin_cases c <;> rfl
  have use := all (u 0) (u 1) (u 2) (u 3) (z 0) (z 1) (z 2) (z 3)
  rw [eu, ez] at use
  exact use h both k

/-- The first digit at the indicated site of the representative layout. -/
@[expose]
def pattern (p : Case) (c : I) (j : J) : ZMod 3 := digits (signs p) (shifts p) c j

theorem ten_layouts {G : Type*} [Fintype G] [CommGroup G] {n : ℕ} (H : Higher 3 n G) :
    ∃ (L : Higher 3 n G) (k : Bool) (f : Chart k G) (p : Case),
      Used k p ∧ ∀ c j, (code L f c j : ZMod 3) = pattern p c j := by
  obtain ⟨k,f,u,z,h,e⟩ := small_layout H
  obtain ⟨t,a,ha,p,hp,b,g⟩ := cover k u z h (no_single e)
  let f' := f.reorder t a ha
  have eq (c j) : adjust b (code H f' c j) = pattern p c j := by
    change adjust b (code H f (permute k t a c) j) = _
    rw [e, pattern, digits, digits, (g c).2, ← (g c).1]
    split
    · rfl
    simp [adjust]
  cases b
  · exact ⟨H,k,f',p,hp,eq⟩
  exact ⟨H.invert,k,f',p,hp,fun c j => (invert_code H f' c j).trans (eq c j)⟩

end ConductorDescent.FortyFour
