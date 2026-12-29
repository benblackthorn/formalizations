module

public import BHFifthNormalize
public import BHP12DecoderPair

/-! Split the labelled arrangements at the first nonidentity block.
Its label determines a translation, so every remaining triple has a
multiplicity given by a disjoint union of four elementary charts. -/

public section

namespace Butson.Fifth.Arrangement

open DirectionLaw DirectionLaw.Optimizer DirectionLaw.Optimizer.Decoder
open Equiv
local notation "Z" => ZMod 5

noncomputable section

/-- Free labels following the first nonidentity block in the four possible positions. -/
abbrev Shape := (Fin 6 × Fin 6 × Fin 6) ⊕ (Fin 6 × Fin 6) ⊕ Fin 6 ⊕ Unit

/-- A constant tuple or a translation and the free labels. -/
abbrev Pattern := Unit ⊕ Z × Shape

private def offset (n : Z) (i : Fin 6) : Fin 6 :=
  if i = 0 then 0 else ⟨(i.val - 1 + n.val) % 5 + 1, by omega⟩

private theorem rotate (n : Z) (i : Fin 6) :
    At (perm (offset n i)) (perm i) (fibre 1 n) := by
  have h : ∀ n : Z, ∀ i : Fin 6, ∀ x : Z,
      perm (offset n i) x * (perm i (1+n) - perm i n) = perm i (x+n) - perm i n := by decide
  apply fit (perm (offset n i)) ((fibre 1 n).trans (perm i))
  intro s
  change perm (offset n i) s * (perm i ((1 : Z)*1+n) - perm i ((1 : Z)*0+n)) =
    perm i ((1 : Z)*s+n) - perm i ((1 : Z)*0+n)
  simp only [one_mul, zero_add, h]

private def encode : Pattern → Code
  | .inl _ => (0,0,0,0)
  | .inr (n,.inl (x,y,z)) => (offset n 1,offset n x,offset n y,offset n z)
  | .inr (n,.inr (.inl (x,y))) => (0,offset n 1,offset n y,offset n x)
  | .inr (n,.inr (.inr (.inl x))) => (0,0,offset n 1,offset n x)
  | .inr (n,.inr (.inr (.inr _))) => (0,0,0,offset n 1)

private def index (x : Fin 6) : Z := (x.val-1 : ℕ)

private def recover : Code → Pattern
  | (a,b,c,d) =>
    if a ≠ 0 then .inr (index a, .inl
      (offset (-index a) b,offset (-index a) c,offset (-index a) d))
    else if b ≠ 0 then .inr (index b, .inr (.inl (offset (-index b) d,offset (-index b) c)))
    else if c ≠ 0 then .inr (index c, .inr (.inr (.inl (offset (-index c) d))))
    else if d ≠ 0 then .inr (index d, .inr (.inr (.inr ())))
    else .inl ()

private theorem undo : Function.LeftInverse recover encode := by
  have pos : ∀ n : Z, offset n 1 ≠ 0 := by decide
  have d : ∀ n : Z, index (offset n 1) = n := by decide
  have back : ∀ n : Z, ∀ i : Fin 6, offset (-n) (offset n i) = i := by decide
  rintro (_|⟨n,⟨x,y,z⟩|⟨x,y⟩|x|u⟩)
  · rfl
  · simp [recover, encode, pos, d, back]
  · simp [recover, encode, pos, d, back]
  · simp [recover, encode, pos, d, back]
  · simp [recover, encode, pos, d]

/-- The splitting is bijective before any matrices are identified. -/
def patterns : Pattern ≃ Normalized := by
  have eq : Nat.card Pattern = Nat.card Code := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    simp only [Pattern, Shape, Code, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_unit, Fintype.card_fin, ZMod.card]
  exact (Equiv.ofBijective encode ((Nat.bijective_iff_injective_and_card _).2
    ⟨undo.injective,eq⟩)).trans codes

/-- Index of the standard chart after multiplying block indices by the first marked index. -/
@[expose] def tail : Shape → Fin 6 × Fin 6 × Fin 6
  | .inl q => q
  | .inr (.inl (x,y)) => (x,0,y)
  | .inr (.inr (.inl x)) => (0,x,0)
  | .inr (.inr (.inr _)) => (0,0,0)

/-- Tuple with the first two directions fixed. -/
@[expose] def triple (p : Fin 6 × Fin 6 × Fin 6) := chart (hue p.1) (hue p.2.1) (hue p.2.2)

private def scale : Shape → Zˣ
  | .inl _ => 1
  | .inr (.inl _) => unitAt 3 (by decide)
  | .inr (.inr (.inl _)) => unitAt 2 (by decide)
  | .inr (.inr (.inr _)) => unitAt 4 (by decide)

/-- The distinguished constant arrangement. -/
theorem all_zero : (patterns (.inl ())).val = plain := by
  funext k
  have h : perm 0 = Equiv.refl Z := Equiv.ext neutral
  rcases five k with rfl | rfl | rfl | rfl | rfl <;> exact h

/-- Transfer each translated shape to a chart with first two labels fixed. -/
theorem shape (n : Z) (p : Shape) :
    Related (triple (tail p)) (patterns (.inr (n,p))).val := by
  apply pack _ _ (fibre 1 n) (scale p) 0
  intro k
  rw [add_zero]
  rcases p with ⟨x,y,z⟩ | ⟨x,y⟩ | x | u
  · rcases five k with rfl | rfl | rfl | rfl | rfl
    · exact rotate n 0
    · exact rotate n 1
    · exact rotate n x
    · exact rotate n y
    · exact rotate n z
  · rcases five k with rfl | rfl | rfl | rfl | rfl
    · exact rotate n 0
    · exact rotate n 0
    · exact rotate n 1
    · exact rotate n y
    · exact rotate n x
  · rcases five k with rfl | rfl | rfl | rfl | rfl
    · exact rotate n 0
    · exact rotate n 0
    · exact rotate n 0
    · exact rotate n 1
    · exact rotate n x
  · rcases five k with rfl | rfl | rfl | rfl | rfl
    · exact rotate n 0
    · exact rotate n 0
    · exact rotate n 0
    · exact rotate n 0
    · exact rotate n 1

end

end Butson.Fifth.Arrangement
