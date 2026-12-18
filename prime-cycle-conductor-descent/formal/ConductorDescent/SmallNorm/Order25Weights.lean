module

public import ConductorDescent.SmallNorm.OutsideLabels
import ConductorDescent.Interval.LagCounts

/-!
# Weight fifty-two and one outside length

No partition into sevens and elevens has weight fifty-two. The outside
cycles all have the same projected label set if there are at most
nineteen labels overall. A label in this common image occurring at most
seven times at a lag counts exactly the cycles of that outside length.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

variable {k q : ℕ} {X : Multiset ℂ} {a c : ℂ} {T : Finset ℂ}

private theorem lengths (least : 7 = k.minFac) (qp : q.Prime) (qd : q ∣ k) :
    q = 7 ∨ q = 11 ∨ 13 ≤ q := by
  have low := Nat.minFac_le_of_dvd qp.two_le qd
  have test : ∀ i : Fin 13, 7 ≤ i.val → i.val.Prime → i.val = 7 ∨ i.val = 11 := by decide
  by_contra! h
  have := test ⟨q, h.2.2⟩ (by dsimp; omega) qp
  simp only at this
  omega

private theorem coprime (qp : q.Prime) (large : 13 ≤ q) : q.Coprime 77 :=
  qp.coprime_iff_not_dvd.mpr fun dv => by
    rcases qp.dvd_mul.mp (show q ∣ 7 * 11 from dv) with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 7) h
      omega
    have := Nat.le_of_dvd (by decide : 0 < 11) h
    omega

/-- A lag of weight fifty-two requires a full cycle of length at least thirteen. -/
theorem outside_cycle (least : 7 = k.minFac) (cyc : Cycles k X) (len : X.card = 52) :
    ∃ q : ℕ, q.Prime ∧ 13 ≤ q ∧ q.Coprime 77 ∧ ∃ a ∈ roots k, cycleBag q a ≤ X := by
  have claim : (∃ i j : ℕ, X.card = 7 * i + 11 * j) ∨
      ∃ q : ℕ, q.Prime ∧ 13 ≤ q ∧ q.Coprime 77 ∧ ∃ a ∈ roots k, cycleBag q a ≤ X := by
    clear len
    induction cyc with
    | nil => exact .inl ⟨0, 0, rfl⟩
    | cons r b rp rd hb _ ih =>
      rcases ih with ⟨i, j, size⟩ | ⟨p, pp, low, cop, u, hu, sub⟩
      · rw [Multiset.card_add, card_cycleBag, size]
        rcases lengths least rp rd with rfl | rfl | large
        · exact .inl ⟨i + 1, j, by omega⟩
        · exact .inl ⟨i, j + 1, by omega⟩
        exact .inr ⟨r, rp, large, coprime rp large, b, hb, le_self_add⟩
      exact .inr ⟨p, pp, low, cop, u, hu, sub.trans le_add_self⟩
  apply claim.resolve_left
  rintro ⟨i, j, size⟩
  omega

/-- Restrict the outside prime by the global label set. -/
theorem outside_prime (hk : 0 < k) (qp : q.Prime) (large : 13 ≤ q) (ha : a ∈ roots k)
    (small : T.card ≤ 19) (hit : powerImage 77 (cycleBag q a) ⊆ T) :
    q = 13 ∨ q = 17 ∨ q = 19 := by
  have len := (labels_exact hk ha qp (coprime qp large)).symm.trans_le (card_le_card hit)
  have test : ∀ i : Fin 20, 13 ≤ i.val → i.val.Prime →
      i.val = 13 ∨ i.val = 17 ∨ i.val = 19 := by decide
  exact test ⟨q, by omega⟩ large qp

private theorem total (hk : 0 < k) (least : 7 = k.minFac) (qp : q.Prime)
    (large : 13 ≤ q) (ha : a ∈ roots k) (small : T.card ≤ 19)
    (hit : powerImage 77 (cycleBag q a) ⊆ T) (mem : c ∈ powerImage 77 (cycleBag q a))
    (cyc : Cycles k X) (cover : powerImage 77 X ⊆ T) :
    ∃ i j l : ℕ, X.card = 7 * i + 11 * j + q * l ∧
      (powerCount 77 c X = l ∨ l + 7 ≤ powerCount 77 c X) := by
  induction cyc with
  | nil => exact ⟨0, 0, 0, by simp [powerCount]⟩
  | @cons r b rp rd hb Y _ ih =>
    have sub : powerImage 77 (cycleBag r b) ⊆ T :=
      (labels_mono _ (le_self_add : cycleBag r b ≤ _ + Y)).trans cover
    obtain ⟨i, j, l, len, num⟩ := ih
      ((labels_mono _ (le_add_self : Y ≤ cycleBag r b + Y)).trans cover)
    rw [Multiset.card_add, card_cycleBag, powerCount_add]
    rcases lengths least rp rd with rfl | rfl | high
    · have := count_collapsed rp (by decide : 7 ∣ 77) b c
      exact ⟨i + 1, j, l, by omega⟩
    · have := count_collapsed rp (by decide : 11 ∣ 77) b c
      exact ⟨i, j + 1, l, by omega⟩
    obtain ⟨same, eq⟩ := same_outside hk ha hb qp rp (coprime qp large) (coprime rp high)
      hit sub (by omega)
    have := count_projected hk hb rp (coprime rp high) (eq ▸ mem)
    refine ⟨i, j, l + 1, ?_, by omega⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- A label from the outside cycle with at most seven hits has either one
or four hits at thirteen, and at most two hits at either larger prime. -/
theorem outside_count (hk : 0 < k) (least : 7 = k.minFac) (qp : q.Prime)
    (large : 13 ≤ q) (ha : a ∈ roots k) (small : T.card ≤ 19)
    (hit : powerImage 77 (cycleBag q a) ⊆ T) (mem : c ∈ powerImage 77 (cycleBag q a))
    (cyc : Cycles k X) (cover : powerImage 77 X ⊆ T) (len : X.card = 52)
    (cap : powerCount 77 c X ≤ 7) :
    (q = 13 → powerCount 77 c X = 1 ∨ powerCount 77 c X = 4) ∧
    (17 ≤ q → powerCount 77 c X ≤ 2) := by
  obtain ⟨i, j, l, size, num⟩ := total hk least qp large ha small hit mem cyc cover
  rcases outside_prime hk qp large ha small hit with rfl | rfl | rfl
  · rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> omega
  · rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with
      rfl | rfl | rfl | rfl <;> omega
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl <;> omega

end ConductorDescent.SmallNorm
