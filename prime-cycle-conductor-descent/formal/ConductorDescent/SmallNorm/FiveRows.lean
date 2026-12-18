module

public import ConductorDescent.SmallNorm.MarkedRows
import ConductorDescent.Boundary.Splitting
import ConductorDescent.Interval.ListCycles

/-!
# Vanishing row and companion at least prime five

Complete the companion by the omitted seventh roots. Apart from a
literal three- or four-set, three or four marked pentagons can occur.
The one possible longer marked block has length eleven and occurs with
two marked pentagons at total row length eighteen.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

universe u

variable {k : ℕ} {S : Finset (Fin 7)} {X Y : Multiset ℂ}

/-- Companions with the omitted seventh roots on different cycles.
At eighteen the three distinct omitted letters mark two pentagons
and one eleven-cycle. -/
@[expose]
def MarkedFive (k : ℕ) (S : Finset (Fin 7)) (X : Multiset ℂ) : Prop :=
  let C := seventhBag Sᶜ
  (X = punctures 5 C ∧ ((S.card = 4 ∧ X.card = 12) ∨ (S.card = 3 ∧ X.card = 16))) ∨
  (S.card = 4 ∧ ∃ b ∈ roots k,
    (X.card = 17 ∧ X = punctures 5 C + cycleBag 5 b) ∨
    (X.card = 19 ∧ X = punctures 5 C + cycleBag 7 b)) ∨
  (S.card = 4 ∧ X.card = 18 ∧ 11 ∣ k ∧ ∃ z R, seventhBag Sᶜ = z ::ₘ R ∧
    X = puncture 11 z + punctures 5 R)

/-- Either the indicated seventh roots occur literally or their
complement marks the cycles of the augmented sum. -/
@[expose]
def FiveForm (k : ℕ) (S : Finset (Fin 7)) (X : Multiset ℂ) : Prop :=
  (∃ Y, Cycles k Y ∧ X = seventhBag S + Y) ∨ MarkedFive k S X

private theorem pentagons (least : 5 = k.minFac) (size : X.card ≤ 19)
    (part : SeventhPart S) (cyc : Cycles k Y)
    (eq : X = punctures 5 (seventhBag Sᶜ) + Y) : FiveForm k S X := by
  have total := congrArg Multiset.card eq
  rw [Multiset.card_add, punctures_card (by decide : Nat.Prime 5), seventh_card,
    Finset.card_compl, Fintype.card_fin] at total
  have cases := part.size
  by_cases nil : Y.card = 0
  · exact .inr (.inl ⟨by rw [eq, Multiset.card_eq_zero.mp nil, add_zero], by omega⟩)
  obtain ⟨q, b, qp, qd, hb, form⟩ := cyc.one_if_short (by omega) (by omega)
  rw [form, card_cycleBag] at total
  have lo := Nat.minFac_le_of_dvd qp.two_le qd
  have ne : q ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ qp)
  refine .inr (.inr (.inl ⟨by omega, b, hb, ?_⟩))
  rcases (show q = 5 ∨ q = 7 by omega) with rfl | rfl
  · exact .inl ⟨by omega, by rw [eq, form]⟩
  exact .inr ⟨by omega, by rw [eq, form]⟩

private theorem eleven_block (least : 5 = k.minFac) (size : X.card ≤ 19)
    (part : SeventhPart S) {q : ℕ} (qp : q.Prime) (qd : q ∣ k) (big : 5 + 6 ≤ q)
    {z : ℂ} {R : Multiset ℂ} (split : seventhBag Sᶜ = z ::ₘ R) (cyc : Cycles k Y)
    (eq : X = puncture q z + (punctures 5 R + Y)) : FiveForm k S X := by
  have total := congrArg Multiset.card eq
  rw [Multiset.card_add, Multiset.card_add, puncture_card qp,
    punctures_card (by decide : Nat.Prime 5)] at total
  have len := congrArg Multiset.card split
  rw [seventh_card, Finset.card_compl, Fintype.card_fin, Multiset.card_cons] at len
  have cases := part.size
  have ne : q ≠ 12 := fun h => (by decide : ¬ Nat.Prime 12) (h ▸ qp)
  obtain rfl : q = 11 := by omega
  have nil : Y.card = 0 := by
    by_contra h
    obtain ⟨r, a, rp, rd, _, e⟩ := cyc.one_if_short (by omega) (by omega)
    have := Nat.minFac_le_of_dvd rp.two_le rd
    rw [e, card_cycleBag] at total
    omega
  exact .inr (.inr (.inr ⟨by omega, by omega, qd, z, R, split, by
    rw [eq, Multiset.card_eq_zero.mp nil, add_zero]⟩))

theorem five_form (ho : Odd k) (least : 5 = k.minFac) (sd : 7 ∣ k)
    (size : X.card ≤ 19) (part : SeventhPart S) (letters : AllLetters k X)
    (sum : X.sum = (seventhBag S).sum) : FiveForm k S X := by
  have jump (q : ℕ) (qp : q.Prime) (qd : q ∣ k) (other : q ≠ 7) (diff : q ≠ 5) :
      5 + 6 ≤ q := by
    have lo := Nat.minFac_le_of_dvd qp.two_le qd
    have test : ∀ i : Fin 11, i.val.Prime → i.val < 5 ∨ i.val = 5 ∨ i.val = 7 := by decide
    by_contra! h
    have := test ⟨q, h⟩ qp
    dsimp only at this
    omega
  have len : (seventhBag Sᶜ).card = 7 - S.card := by rw [seventh_card, Finset.card_compl]; rfl
  have options := part.size
  have bound := Interval.below_threshold ho least
    (n := (seventhBag Sᶜ).card + X.card) (.inr (.inl ⟨rfl, by omega⟩))
  rcases marked_row ho.pos sd (by decide) least jump letters sum bound (by omega) with
    literal | ⟨Y, cyc, eq⟩ | ⟨q, qp, qd, big, z, R, split, Y, cyc, eq⟩
  · exact .inl literal
  · exact pentagons least size part cyc eq
  exact eleven_block least size part qp qd big split cyc eq

/-- With least prime five, every vanishing row through nineteen sites has
a companion of one of the stated forms after an allowed phase. -/
theorem five_companion {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    (ho : Odd k) (least : 5 = k.minFac) (size : Fintype.card G ≤ 19)
    (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0) :
    7 ∣ k ∧ Cycles k (rowBag A) ∧ ∃ a ∈ roots k, ∃ S : Finset (Fin 7),
      SeventhPart S ∧ FiveForm k S (rowBag (phase a B)) := by
  obtain ⟨sd, a, ha, S, part, sum⟩ := seven_companion ho least.le pair zero
  have first := short_zero_cycles ho least _ (letters_rowBag A pair.1)
    (by rw [card_rowBag]; omega) zero
  exact ⟨sd, first, a, ha, S, part, five_form ho least sd (by rwa [card_rowBag]) part
    (letters_rowBag _ (phase_row _ ha _ pair.2.1)) sum⟩

end ConductorDescent.SmallNorm
