module

public import ConductorDescent.SmallNorm.LineRestrictions
import ConductorDescent.Interval.PowerImages

/-!
# Avoiding both families of lines

For two different prime lengths, taking the first prime power
removes the dependence on the first site, and conversely.
Thus the two sites can be chosen independently to avoid all
lines in the two directions.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k m n l r s : ℕ} {X Y : Multiset ℂ} {u v : ℂ}

theorem PartialBlock.powered (part : PartialBlock r u X) (dv : r ∣ m)
    {x : ℂ} (mem : x ∈ X) : x ^ m = u ^ m := by
  obtain ⟨i, rfl⟩ := dv
  rw [pow_mul, pow_mul, part.2 x mem]

theorem PartialBlock.avoid (part : PartialBlock r u X) (rp : r.Prime) (cop : r.Coprime s)
    (f : ℂ → ℂ) (inj : Function.Injective f) (T : Finset ℂ) (few : T.card < X.card) :
    ∃ x ∈ X, f (x ^ s) ∉ T := by
  by_contra! covered
  have low : X.toFinset.card ≤ T.card := by
    apply card_le_card_of_injOn (fun x => f (x ^ s))
    · exact fun _ h => covered _ (Multiset.mem_toFinset.mp h)
    intro x hx y hy eq
    exact Interval.equal_powers cop rp.pos ((part.2 x (Multiset.mem_toFinset.mp hx)).trans
      (part.2 y (Multiset.mem_toFinset.mp hy)).symm) (inj eq)
  exact few.not_ge ((Multiset.toFinset_card_of_nodup part.1).symm.trans_le low)

theorem ratio_good (hk : 0 < k) (least : 3 < k.minFac)
    (hu : u ∈ roots k) (hv : v ∈ roots k) (different : u ^ m ≠ v ^ m) :
    NontrivialRatio (u ^ m / v ^ m) := by
  refine ratio_of_least hk least ?_ (div_ne_one_of_ne different)
  rw [div_eq_mul_inv, ← star_eq_inv hk.ne' (letter_pow hv)]
  exact letter_product_star (letter_pow hu) (letter_pow hv)

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {p : Fin n → ℕ} {a : Fin n → ℂ} {q : Fin l → ℕ} {b : Fin l → ℂ}

/-- Neither prime cycle can be filled with single contributions,
and in each direction there are fewer lines than available letters. -/
@[expose]
def LineBounds (m r s : ℕ) (p : Fin n → ℕ) (a : Fin n → ℂ) (q : Fin l → ℕ) (b : Fin l → ℂ)
    (X Y : Multiset ℂ) : Prop :=
  ∀ h, NontrivialRatio h →
    allowance m p a r h + allowance m q b r h < r ∧
    allowance m p a s h + allowance m q b s h < s ∧
    (lines m p a r h ∪ lines m q b r h).card < Y.card ∧
    (lines m p a s h ∪ lines m q b s h).card < X.card

theorem mixed_rectangle (hk : 0 < k) (least : 3 < k.minFac)
    (rp : r.Prime) (sp : s.Prime) (cop : r.Coprime s) (rd : r ∣ m) (sd : s ∣ m)
    (hA : IsRow k A) (hB : IsRow k B)
    (L : IndexedBlocks m A p a) (R : IndexedBlocks m B q b)
    (lags : ∀ t, t ≠ 1 →
      LengthCycles k (fun i => i = r ∨ i = s) (rowBag (correctedList A B t)))
    (hu : u ∈ roots k) (hv : v ∈ roots k)
    (l : PartialBlock r u X) (right : PartialBlock s v Y)
    (row : (X ≤ rowBag A ∧ Y ≤ rowBag A) ∨ (X ≤ rowBag B ∧ Y ≤ rowBag B))
    (small : LineBounds m r s p a q b X Y) : u ^ m = v ^ m := by
  by_contra diff
  have good := ratio_good hk least hu hv diff
  obtain ⟨first, second, narrow, short⟩ := small _ good
  have nu := pow_ne_zero r (letter_ne_zero hk.ne' hu)
  have nv := pow_ne_zero s (letter_ne_zero hk.ne' hv)
  have inj : Function.Injective (fun c => u ^ r / c) := by
    intro x y eq
    have rev := congrArg Inv.inv eq
    simp only [inv_div] at rev
    exact (div_left_inj₀ nu).mp rev
  obtain ⟨x, hx, away⟩ := l.avoid rp cop
    (· / v ^ s) (fun _ _ e => (div_left_inj₀ nv).mp e) _ short
  obtain ⟨y, hy, miss⟩ := right.avoid sp cop.symm
    _ inj _ narrow
  have eq : (x / y) ^ m = u ^ m / v ^ m := by
    rw [div_pow, l.powered rd hx, right.powered sd hy]
  have edge (Z : Multiset ℂ) (sub : X ≤ Z ∧ Y ≤ Z) : x ∈ Z ∧ y ∈ Z :=
    ⟨Multiset.mem_of_le sub.1 hx, Multiset.mem_of_le sub.2 hy⟩
  obtain ⟨i, ok, cover⟩ := product_line hk hA hB L R lags
    (fun _ h => h.elim (fun e => e.symm ▸ rd) (fun e => e.symm ▸ sd))
    (row.imp (edge _) (edge _)) eq good.ne
  rcases ok with rfl | rfl
  · apply miss
    rw [div_pow, l.2 x hx] at cover
    exact cover.resolve_right first.not_ge
  apply away
  rw [div_pow, right.2 y hy] at cover
  exact cover.resolve_right second.not_ge

theorem rectangle (hk : 0 < k) (least : 5 = k.minFac) (hA : IsRow k A) (hB : IsRow k B)
    (L : IndexedBlocks 35 A p a) (R : IndexedBlocks 35 B q b)
    (lags : ∀ t, t ≠ 1 →
      LengthCycles k (fun i => i = 5 ∨ i = 7) (rowBag (correctedList A B t)))
    (hu : u ∈ roots k) (hv : v ∈ roots k)
    (l : PartialBlock 5 u X) (r : PartialBlock 7 v Y)
    (row : (X ≤ rowBag A ∧ Y ≤ rowBag A) ∨ (X ≤ rowBag B ∧ Y ≤ rowBag B))
    (small : LineBounds 35 5 7 p a q b X Y) : u ^ 35 = v ^ 35 :=
  mixed_rectangle hk (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hA hB L R lags hu hv l r row small

end ConductorDescent.SmallNorm
