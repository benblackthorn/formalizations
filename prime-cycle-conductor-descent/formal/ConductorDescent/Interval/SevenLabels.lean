module

public import ConductorDescent.Interval.TrianglePentagons

/-!
# Two complete sets of directions

Six nonidentity seventh roots require one whole row of seventh-root
labels. The four nonidentity fifth roots then require the other row.
All six directed edges in the first row have distinct labels.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary Finset

variable {p : ℕ} {a b c d : ℂ} {S : Finset ℂ}

/-- A set contains p distinct pth roots. -/
@[expose]
def Full (p : ℕ) (S : Finset ℂ) : Prop :=
  ∃ U : Finset ℂ, U ⊆ S ∧ U.card = p ∧ ∀ z ∈ U, z ^ p = 1

private theorem thin (na : a ≠ 0) (nb : b ≠ 0) (h : ¬ (a ^ p = 1 ∧ b ^ p = 1)) :
    ∃ T : Finset ℂ, T.card ≤ 2 ∧ ∀ z ∈ ratios a b, z ^ p = 1 → z ∈ T := by
  have size (x y : ℂ) : ({x, y} : Finset ℂ).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have neq : a ^ p ≠ b ^ p ∨ (a ^ p ≠ 1 ∧ b ^ p ≠ 1) := by
    by_cases e : a ^ p = b ^ p
    · right
      exact ⟨fun f => h ⟨f, e.symm.trans f⟩, fun f => h ⟨e.trans f, f⟩⟩
    exact .inl e
  rcases neq with e | ⟨x, y⟩
  · by_cases x : a ^ p = 1
    · have y : b ^ p ≠ 1 := fun f => h ⟨x, f⟩
      refine ⟨_, size a a⁻¹, fun z hz => ?_⟩
      simp only [ratios, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [inv_pow, div_pow, div_eq_one_iff_eq (pow_ne_zero p na),
          div_eq_one_iff_eq (pow_ne_zero p nb), y, e, Ne.symm e]
    · refine ⟨_, size b b⁻¹, fun z hz => ?_⟩
      simp only [ratios, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [inv_pow, div_pow, div_eq_one_iff_eq (pow_ne_zero p na),
          div_eq_one_iff_eq (pow_ne_zero p nb), x, e, Ne.symm e]
  · refine ⟨_, size (a / b) (b / a), fun z hz => ?_⟩
    simp only [ratios, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [inv_pow, x, y]

private theorem thick (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) (nd : d ≠ 0)
    (seven : Full 7 (insert 1 (ratios a b ∪ ratios c d))) :
    (a ^ 7 = 1 ∧ b ^ 7 = 1) ∨ (c ^ 7 = 1 ∧ d ^ 7 = 1) := by
  by_contra h
  obtain ⟨T, sizeT, ht⟩ := thin na nb (fun g => h (.inl g))
  obtain ⟨U, sizeU, hu⟩ := thin nc nd (fun g => h (.inr g))
  obtain ⟨V, sub, card, all⟩ := seven
  have incl : V ⊆ insert 1 (T ∪ U) := by
    intro z hz
    have hit := sub hz
    simp only [mem_insert, mem_union] at hit ⊢
    exact hit.imp id fun g => g.imp (fun l => ht z l (all z hz)) (fun r => hu z r (all z hz))
  have := (card_le_card incl).trans ((card_insert_le _ _).trans
    (Nat.succ_le_succ (card_union_le T U)))
  omega

theorem power_ratios (left : a ^ p = 1) (right : b ^ p = 1) :
    ∀ z ∈ ratios a b, z ^ p = 1 := by
  intro z hz
  simp only [ratios, mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [inv_pow, div_pow, left, right]

private theorem focused (nc : c ≠ 0) (nd : d ≠ 0) (ha : a ^ 7 = 1) (hb : b ^ 7 = 1)
    (five : Full 5 (insert 1 (ratios a b ∪ ratios c d)))
    (seven : Full 7 (insert 1 (ratios a b ∪ ratios c d))) :
    c ^ 5 = 1 ∧ d ^ 5 = 1 ∧ (ratios a b).card = 6 := by
  have both : c ^ 5 = 1 ∧ d ^ 5 = 1 := by
    by_contra h
    obtain ⟨T, small, ht⟩ := thin nc nd h
    obtain ⟨U, sub, card, all⟩ := five
    have incl : U ⊆ insert 1 T := by
      intro z hz
      have hit := sub hz
      simp only [mem_insert, mem_union] at hit ⊢
      rcases hit with rfl | l | r
      · exact .inl rfl
      · exact .inl (coprime_roots (by decide : Nat.Coprime 5 7) (all z hz) (power_ratios ha hb z l))
      · exact .inr (ht z r (all z hz))
    have := (card_le_card incl).trans (card_insert_le _ _)
    omega
  obtain ⟨U, sub, card, all⟩ := seven
  have incl : U ⊆ insert 1 (ratios a b) := by
    intro z hz
    have hit := sub hz
    simp only [mem_insert, mem_union] at hit ⊢
    rcases hit with rfl | l | r
    · exact .inl rfl
    · exact .inr l
    · exact .inl (coprime_roots (by decide : Nat.Coprime 7 5) (all z hz)
        (power_ratios both.1 both.2 z r))
  have := (card_le_card incl).trans (card_insert_le _ _)
  exact ⟨both.1, both.2, Nat.le_antisymm (ratios_size _ _) (by omega)⟩

theorem separate_labels (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) (nd : d ≠ 0)
    (five : Full 5 (insert 1 (ratios a b ∪ ratios c d)))
    (seven : Full 7 (insert 1 (ratios a b ∪ ratios c d))) :
    (a ^ 7 = 1 ∧ b ^ 7 = 1 ∧ c ^ 5 = 1 ∧ d ^ 5 = 1 ∧ (ratios a b).card = 6) ∨
    (c ^ 7 = 1 ∧ d ^ 7 = 1 ∧ a ^ 5 = 1 ∧ b ^ 5 = 1 ∧ (ratios c d).card = 6) := by
  rcases thick na nb nc nd seven with ⟨l, r⟩ | ⟨l, r⟩
  · exact .inl ⟨l, r, focused nc nd l r five seven⟩
  · rw [union_comm] at five seven
    exact .inr ⟨l, r, focused na nb l r five seven⟩

end ConductorDescent.Interval.Triangles
