module

/- Pure finite subgroup step. A move acts on an ORDERED triple.
   H p q must mean a single automorphism realizes both moves. -/
namespace BHP3CRT.Rotations

/-- Labels of the three roots of a cubic. -/
public inductive Label where
  | o | a | b

/-- The identity, two cycles and three transpositions of the root labels. -/
public inductive Move where
  | stay | turn | back | fixO | fixA | fixB

open Label Move

/-- Permute the three labeled roots by the chosen move. -/
@[expose] public def act : Move → Label → Label
  | stay, i => i
  | turn, o => a
  | turn, a => b
  | turn, b => o
  | back, o => b
  | back, a => o
  | back, b => a
  | fixO, o => o
  | fixO, a => b
  | fixO, b => a
  | fixA, o => b
  | fixA, a => a
  | fixA, b => o
  | fixB, o => a
  | fixB, a => o
  | fixB, b => b

/-- Parity of the permutation, true for the transpositions. -/
@[expose] public def odd : Move → Bool
  | stay | turn | back => false
  | fixO | fixA | fixB => true

-- The default is unreachable for two different images.
/-- Recover a permutation from the distinct images of the first two labels. -/
@[expose] public def code : Label → Label → Move
  | o, b => fixO
  | a, b => turn
  | a, o => fixB
  | b, o => back
  | b, a => fixA
  | _, _ => stay

public theorem encode (i j k : Label) (h : i ≠ j) (t : j ≠ k) (u : k ≠ i) :
    act (code i j) o = i ∧ act (code i j) a = j ∧ act (code i j) b = k := by
  cases i <;> cases j <;> cases k <;>
    first | exact False.elim (h rfl) | exact False.elim (t rfl)
          | exact False.elim (u rfl) | exact ⟨rfl, rfl, rfl⟩

/-- Compose the permutations, applying the second one first. -/
@[expose] public def comp (p q : Move) : Move :=
  code (act p (act q o)) (act p (act q a))

public theorem act_comp (p q : Move) (i : Label) :
    act (comp p q) i = act p (act q i) := by
  cases p <;> cases q <;> cases i <;> rfl

/-- A relation on permutation pairs is closed under componentwise composition. -/
@[expose] public def Closed (H : Move → Move → Prop) : Prop :=
  ∀ {p q u v : Move}, H p q → H u v → H (comp p u) (comp q v)

/-- The first label can reach each of the other two under the first projection. -/
@[expose] public def Reaches (H : Move → Move → Prop) : Prop :=
  (∃ p q, H p q ∧ act p o = a) ∧ (∃ p q, H p q ∧ act p o = b)

variable {H : Move → Move → Prop}

private theorem lift_turn (cl : Closed H) (tr : Reaches H) : ∃ v, H turn v := by
  obtain ⟨⟨p, q, h, e⟩, ⟨u, v, k, f⟩⟩ := tr
  have l : p = turn ∨ p = fixB := by
    cases p <;> first | exact Or.inl rfl | exact Or.inr rfl | cases e
  have r : u = back ∨ u = fixA := by
    cases u <;> first | exact Or.inl rfl | exact Or.inr rfl | cases f
  rcases l with rfl | rfl
  · exact ⟨q, h⟩
  · rcases r with rfl | rfl
    · exact ⟨comp v v, cl k k⟩
    · exact ⟨comp v q, cl k h⟩

/-- Square of the permutation of the three coordinates under composition. -/
private def sq (p : Move) := comp p p
/-- Third power of the permutation, detecting whether it is a reflection. -/
private def cube (p : Move) := comp (sq p) p

-- t = p^3 is a reflection or the identity, according to parity.
/-- Word isolating a turn in the factor where the first move reverses orientation. -/
private def wordA (p u : Move) :=
  comp (comp (comp (cube p) u) (cube p)) (comp (sq (sq u)) u)

/-- Word isolating a turn in the factor where the first move preserves orientation. -/
private def wordB (p u : Move) :=
  comp (comp (comp (cube p) (sq u)) (cube p)) (sq u)

private theorem A_left (p : Move) (h : odd p = true) : wordA p turn = turn := by
  cases p <;> first | rfl | cases h

private theorem A_right (q v : Move) (h : odd q = false) : wordA q v = stay := by
  cases q <;> cases v <;> first | rfl | cases h

private theorem B_left (p : Move) (h : odd p = false) : wordB p turn = turn := by
  cases p <;> first | rfl | cases h

private theorem B_right (q v : Move) (h : odd q = true) : wordB q v = stay := by
  cases q <;> cases v <;> first | rfl | cases h

private theorem different (x y : Bool) (ne : x ≠ y) :
    (x = true ∧ y = false) ∨ (x = false ∧ y = true) := by
  cases x <;> cases y <;>
    first | exact False.elim (ne rfl) | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩

private theorem left_only (cl : Closed H) (tr : Reaches H)
    {p q : Move} (h : H p q) (ne : odd p ≠ odd q) : H turn stay := by
  obtain ⟨v, g⟩ := lift_turn cl tr
  have t : H (cube p) (cube q) := cl (cl h h) h
  have w : H (sq turn) (sq v) := cl g g
  rcases different _ _ ne with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · have z : H (wordA p turn) (wordA q v) :=
      cl (cl (cl t g) t) (cl (cl w w) g)
    rw [A_left p hp, A_right q v hq] at z
    exact z
  · have z : H (wordB p turn) (wordB q v) := cl (cl (cl t w) t) w
    rw [B_left p hp, B_right q v hq] at z
    exact z

public theorem independent (cl : Closed H) (left : Reaches H)
    (right : Reaches (fun p q => H q p))
    (cross : ∃ p q, H p q ∧ odd p ≠ odd q) : H turn stay ∧ H stay turn := by
  obtain ⟨p, q, h, ne⟩ := cross
  have rev : Closed (fun u v => H v u) := by
    intro u v r s hv hs
    exact cl hv hs
  exact ⟨left_only cl left h ne,
    left_only (H := fun u v => H v u) rev right (p := q) (q := p) h (fun e => ne e.symm)⟩

end BHP3CRT.Rotations
