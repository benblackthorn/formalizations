module

public import ConductorDescent.SmallNorm.FivePartitions
import ConductorDescent.SmallNorm.ProjectedCompanions

/-!
# The possible rows at eighteen and their projections

The literal companions have three pentagons or two seven-cycles in
addition to the prescribed seventh roots. The punctured companion
has one eleven-cycle and two pentagons before deleting the marks.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

universe u

variable {k q : ℕ} {X : Multiset ℂ} {S : Finset (Fin 7)}
  {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

/-- The two literal alternatives for a companion of length eighteen. -/
@[expose]
def EighteenLiteral (k : ℕ) (S : Finset (Fin 7)) (X : Multiset ℂ) : Prop :=
  ∃ Y, ((S.card = 3 ∧ Three k 5 5 5 Y) ∨ (S.card = 4 ∧ Two k 7 7 Y)) ∧
    X = seventhBag S + Y

/-- The three marked cycles use different seventh roots. -/
@[expose]
def EighteenMarked (k : ℕ) (S : Finset (Fin 7)) (X : Multiset ℂ) : Prop :=
  S.card = 4 ∧ 11 ∣ k ∧ ∃ z R, seventhBag Sᶜ = z ::ₘ R ∧
    X = puncture 11 z + punctures 5 R

theorem eighteen_rows (ho : Odd k) (least : 5 = k.minFac) (size : Fintype.card G = 18)
    (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0) :
    7 ∣ k ∧ (Two k 5 13 (rowBag A) ∨ Two k 7 11 (rowBag A)) ∧
      ∃ a ∈ roots k, ∃ S : Finset (Fin 7), SeventhPart S ∧
        (EighteenLiteral k S (rowBag (phase a B)) ∨ EighteenMarked k S (rowBag (phase a B))) := by
  obtain ⟨sd, layout, a, ha, S, part, form⟩ := five_partitions ho least (by omega) pair zero
  have first : Two k 5 13 (rowBag A) ∨ Two k 7 11 (rowBag A) := by
    have := card_rowBag A
    rcases layout with (h | h | h | h | h) | odd
    · omega
    · omega
    · omega
    · omega
    · exact h.2
    unfold FiveOdd at odd
    omega
  refine ⟨sd, first, a, ha, S, part, ?_⟩
  have len := card_rowBag (phase a B)
  have cases := part.size
  rcases form with ⟨Y, h, eq⟩ | marked
  · rw [eq, Multiset.card_add, seventh_card] at len
    rcases h with h | h | h | h | h | h
    · omega
    · omega
    · exact .inl ⟨Y, .inr ⟨by omega, h.2⟩, eq⟩
    · omega
    · exact .inl ⟨Y, .inl ⟨by omega, h.2⟩, eq⟩
    omega
  rcases marked with h | ⟨_, _, _, h⟩ | ⟨four, _, rest⟩
  · omega
  · omega
  exact .inr ⟨four, rest⟩

theorem EighteenLiteral.power (h : EighteenLiteral k S X) (qp : q.Prime) (large : 11 ≤ q)
    (two : X.sum * star X.sum = 2) :
    (X.map (· ^ q)).sum * star (X.map (· ^ q)).sum = 2 := by
  have fp : Nat.Prime 5 := by decide
  have sp : Nat.Prime 7 := by decide
  have f := (Nat.coprime_primes qp fp).mpr (by omega)
  have s := (Nat.coprime_primes qp sp).mpr (by omega)
  obtain ⟨Y, ⟨_, tail⟩ | ⟨_, tail⟩, eq⟩ := h
  · exact literal_power qp (by omega) eq (tail.cycles fp fp fp)
      (tail.vanish fp fp fp f f f) two
  exact literal_power qp (by omega) eq (tail.cycles sp sp) (tail.vanish sp sp s s) two

theorem EighteenMarked.sum (h : EighteenMarked k S X) :
    X.sum = -(seventhBag Sᶜ).sum := by
  obtain ⟨_, _, z, R, form, eq⟩ := h
  rw [eq, Multiset.sum_add, puncture_sum (by decide : Nat.Prime 11),
    punctures_sum (by decide : Nat.Prime 5), form, Multiset.sum_cons, neg_add]

theorem EighteenMarked.thirteen (h : EighteenMarked k S X) (fd : 5 ∣ k) (sd : 7 ∣ k)
    (two : X.sum * star X.sum = 2) :
    (X.map (· ^ 13)).sum * star (X.map (· ^ 13)).sum = 2 := by
  apply missing_power (by decide : Nat.Prime 13) (by decide) h.sum _ two
  obtain ⟨_, ed, z, R, form, eq⟩ := h
  have legal := seventh_letters sd Sᶜ
  rw [form] at legal
  rw [eq, Multiset.map_add, Multiset.sum_add,
    puncture_power (by decide : Nat.Prime 11) ed (legal z (Multiset.mem_cons_self _ _))
      (by decide),
    punctures_power (by decide : Nat.Prime 5) fd
      (fun w hw => legal w (Multiset.mem_cons_of_mem hw)) (by decide), form,
    Multiset.map_cons, Multiset.sum_cons, neg_add]

end ConductorDescent.SmallNorm
