module

public import ConductorDescent.SmallNorm.SamePrimeLines
public import ConductorDescent.Applications.LengthCycles
public import ConductorDescent.Statements.Cycles

/-!
# Lines covering a rectangle of mixed products

Every ordered pair of distinct sites occurs at a nonidentity lag.
For a product with nonidentity projected label, the cycle covering
its occurrence therefore has one of the powers supplied by an edge
of the same prime length, provided the directions are too few.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k m n l r : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {p : Fin n → ℕ} {a : Fin n → ℂ} {q : Fin l → ℕ} {b : Fin l → ℂ}
  {z x y : ℂ} {t : G} {P : ℕ → Prop}

theorem line_alternative (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B)
    (L : IndexedBlocks m A p a) (R : IndexedBlocks m B q b)
    (rp : r.Prime) (dv : r ∣ m) (hz : z ∈ roots k) (ne : z ^ m ≠ 1)
    (sub : cycleBag r z ≤ rowBag (correctedList A B t)) :
    z ^ r ∈ lines m p a r (z ^ m) ∪ lines m q b r (z ^ m) ∨
      r ≤ allowance m p a r (z ^ m) + allowance m q b r (z ^ m) := by
  by_cases yes : z ^ r ∈ lines m p a r (z ^ m) ∪ lines m q b r (z ^ m)
  · exact .inl yes
  have cover : (cycleBag r z).toFinset ⊆ contributions A t r z ∪ contributions B t r z := by
    intro u hu
    have hit := Multiset.mem_toFinset.mp hu
    have diff : u ≠ 1 := by
      intro e
      have power := cycle_power rp hit
      obtain ⟨s, h⟩ := dv
      apply ne
      rw [h, pow_mul, ← power, e, one_pow, one_pow]
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le sub hit)
    rcases i with (_ | x) | (_ | x)
    · exact (diff rfl).elim
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hit⟩, rfl⟩))
    · exact (diff rfl).elim
    exact mem_union.mpr (.inr (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hit⟩, rfl⟩))
  have bound := (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add
    (L.few_contributions hk hA rp dv t (fun h => yes (mem_union.mpr (.inl h))))
    (R.few_contributions hk hB rp dv t (fun h => yes (mem_union.mpr (.inr h))))))
  rw [Multiset.toFinset_card_of_nodup (full_block rp (letter_ne_zero hk.ne' hz)).1,
    card_cycleBag] at bound
  exact .inr bound

private theorem at_shift (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B)
    (edge : (x ∈ rowBag A ∧ y ∈ rowBag A) ∨ (x ∈ rowBag B ∧ y ∈ rowBag B))
    (ne : (x / y) ^ m ≠ 1) :
    ∃ t : G, t ≠ 1 ∧ x / y ∈ rowBag (correctedList A B t) := by
  have lift (W : G → ℂ) (row : IsRow k W) (mem : x ∈ rowBag W ∧ y ∈ rowBag W) :
      ∃ t : G, t ≠ 1 ∧ ∃ i, W i * star (W (i * t)) = x / y := by
    obtain ⟨i, _, l⟩ := Multiset.mem_map.mp mem.1
    obtain ⟨j, _, r⟩ := Multiset.mem_map.mp mem.2
    refine ⟨i⁻¹ * j, ?_, i, by rw [mul_inv_cancel_left, star_eq_inv hk.ne' (row _),
      l, r, div_eq_mul_inv]⟩
    intro eq
    exact ne (by rw [← l, ← r, inv_mul_eq_one.mp eq, div_self
      (letter_ne_zero hk.ne' (row _)), one_pow])
  rcases edge with left | right
  · obtain ⟨s, diff, i, eq⟩ := lift _ hA left
    exact ⟨s, diff, Multiset.mem_map.mpr ⟨.inl (some i), mem_univ_val _, eq⟩⟩
  obtain ⟨s, diff, i, eq⟩ := lift _ hB right
  exact ⟨s, diff, Multiset.mem_map.mpr ⟨.inr (some i), mem_univ_val _, eq⟩⟩

private theorem containing {X : Multiset ℂ} (len : LengthCycles k P X) (mem : z ∈ X) :
    ∃ r, r.Prime ∧ P r ∧ ∃ w ∈ roots k, cycleBag r w ≤ X ∧ z ∈ cycleBag r w := by
  induction len with
  | nil => simp at mem
  | cons i a ip _ ha ok _ ih =>
    rcases Multiset.mem_add.mp mem with left | right
    · exact ⟨i, ip, ok, a, ha, le_self_add, left⟩
    obtain ⟨r, rp, h, w, hw, sub, hit⟩ := ih right
    exact ⟨r, rp, h, w, hw, sub.trans le_add_self, hit⟩

/-- A product on either row has an allowed power or the two rows
supply at least as many directions as the cycle length. -/
theorem product_line (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B)
    (L : IndexedBlocks m A p a) (R : IndexedBlocks m B q b)
    (lags : ∀ t, t ≠ 1 → LengthCycles k P (rowBag (correctedList A B t)))
    (div : ∀ r, P r → r ∣ m)
    (edge : (x ∈ rowBag A ∧ y ∈ rowBag A) ∨ (x ∈ rowBag B ∧ y ∈ rowBag B))
    {h : ℂ} (ratio : (x / y) ^ m = h) (ne : h ≠ 1) :
    ∃ r, P r ∧ ((x / y) ^ r ∈ lines m p a r h ∪ lines m q b r h ∨
      r ≤ allowance m p a r h + allowance m q b r h) := by
  obtain ⟨s, diff, mem⟩ := at_shift hk hA hB edge (ratio.trans_ne ne)
  obtain ⟨r, rp, ok, w, hw, sub, hit⟩ := containing (lags s diff) mem
  have power := cycle_power rp hit
  have high : w ^ m = h := by
    obtain ⟨j, e⟩ := div r ok
    rwa [e, pow_mul, ← power, ← pow_mul, ← e]
  have result := line_alternative hk hA hB L R rp (div _ ok) hw (high.trans_ne ne) sub
  rw [high, ← power] at result
  exact ⟨r, ok, result⟩

end ConductorDescent.SmallNorm
