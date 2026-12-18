module

public import ConductorDescent.SmallNorm.ProjectedLevels
public import ConductorDescent.SmallNorm.SignedTen
import ConductorDescent.SmallNorm.PowerMultiplicity
import ConductorDescent.SmallNorm.Generators
import ConductorDescent.SmallNorm.OutsideLabels
import ConductorDescent.Interval.Realization

/-!
# Fifth powers with arbitrary phases

A triangle survives the fifth power, whereas each pentagon
supplies five equal letters. If a corrected list splits into triangles
and pentagons, the three multiplicities in each coset of the third
roots after projection are congruent modulo five. The same projection leaves at most four
occupied cosets in a short row.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

open Boundary Finset ConductorDescent.Interval

universe u

variable {k : ℕ} {X : Multiset ℂ} {G : Type u} [Fintype G] {A B : G → ℂ}

/-- Three entries in the coset of a phase. -/
@[expose]
noncomputable def triple (a : ℂ) : Multiset ℂ :=
  a ::ₘ (a * root 3) ::ₘ {a * root 3 ^ 2}

/-- The projected inventories after raising the rows to the fifth power. -/
inductive Inventory (k : ℕ) (X : Multiset ℂ) : Prop
  | positive (a b c : ℂ) (ha : a ∈ roots k) (hb : b ∈ roots k) (hc : c ∈ roots k)
      (form : X = 1 ::ₘ (triple a + (triple b + triple c)))
  | third (a b : ℂ) (ha : a ∈ roots k) (hb : b ∈ roots k)
      (form : X = root 3 ::ₘ root 3 ^ 2 ::ₘ (triple a + Multiset.replicate 5 b))
  | fifth (a b : ℂ) (ha : a ∈ roots k) (hb : b ∈ roots k)
      (form : X = Multiset.replicate 4 1 + (triple a + triple b))

private theorem triangle_fifth (a : ℂ) : (cycleBag 3 a).map (· ^ 5) = triple (a ^ 5) := by
  rw [show (cycleBag 3 a).map (· ^ 5) = cycleBag 3 (a ^ 5) by
    conv_rhs => rw [cycle_generator
      ((root_primitive 3 (by decide)).pow_of_coprime 5 (by decide))]
    rw [cycleBag, rowBag, rowBag, Multiset.map_map]
    simp only [Function.comp_def, mul_pow, pow_right_comm (root 3) _ 5]]
  rw [cycleBag, rowBag, show (univ : Finset (Fin 3)).val = 0 ::ₘ 1 ::ₘ {2} by decide]
  simp [triple]

private theorem third_fifth :
    (puncture 3 1).map (· ^ 5) = root 3 ::ₘ {root 3 ^ 2} := by
  have eq := triangle_fifth 1
  simpa [← recover_puncture (by decide : Nat.Prime 3), triple] using eq

private theorem fifth_fifth :
    (puncture 5 1).map (· ^ 5) = Multiset.replicate 4 1 := by
  have eq := cycle_repeat (by decide : Nat.Prime 5) (dvd_refl 5) 1
  rw [← recover_puncture (by decide : Nat.Prime 5), Multiset.map_cons, one_pow,
    show 5 = 4 + 1 from rfl, Multiset.replicate_succ, Multiset.cons_inj_right] at eq
  exact eq

theorem inventory (form : ShortRow k (rowBag A)) :
    Inventory k (rowBag (fun x => A x ^ 5)) := by
  have map : rowBag (fun x => A x ^ 5) = (rowBag A).map (· ^ 5) := by
    rw [rowBag, rowBag, Multiset.map_map]
    rfl
  rw [map]
  cases form with
  | positive cycles eq =>
    obtain ⟨_, a, ha, _, ⟨_, _, b, hb, c, hc, rfl⟩, rfl⟩ := cycles
    rw [eq, Multiset.map_cons, one_pow, Multiset.map_add, Multiset.map_add,
      triangle_fifth, triangle_fifth, triangle_fifth]
    exact .positive _ _ _ (letter_pow ha) (letter_pow hb) (letter_pow hc) rfl
  | third cycles eq =>
    obtain ⟨_, _, a, ha, b, hb, rfl⟩ := cycles
    rw [eq, Multiset.map_add, third_fifth, Multiset.map_add, triangle_fifth,
      cycle_repeat (by decide : Nat.Prime 5) (dvd_refl 5)]
    exact .third (a ^ 5) (b ^ 5) (letter_pow ha) (letter_pow hb)
      (by rw [Multiset.cons_add, Multiset.singleton_add])
  | fifth _ cycles eq =>
    obtain ⟨_, _, a, ha, b, hb, rfl⟩ := cycles
    rw [eq, Multiset.map_add, fifth_fifth, Multiset.map_add, triangle_fifth, triangle_fifth]
    exact .fifth _ _ (letter_pow ha) (letter_pow hb) rfl

private theorem congruent (hk : 0 < k)
    (h : LengthCycles k (fun q => q = 3 ∨ q = 5) X) (a b : ℂ) (same : a ^ 3 = b ^ 3) :
    powerCount 5 a X % 5 = powerCount 5 b X % 5 := by
  induction h with
  | nil => rfl
  | @cons q z qp _ hz alt Y _ ih =>
    rw [powerCount_add, powerCount_add]
    rcases alt with rfl | rfl
    · rw [count_coprime hk hz qp (by decide), count_coprime hk hz qp (by decide), same]
      omega
    rw [count_full qp (dvd_refl 5), count_full qp (dvd_refl 5)]
    split_ifs <;> omega

variable [Group G]

/-- Corrected multiplicity of one projected ratio. -/
@[expose]
noncomputable def pooled (A B : G → ℂ) (t : G) (z : ℂ) : ℕ :=
  (if 1 = z then 2 else 0) + (products t A).count z + (products t B).count z

private theorem project (A B : G → ℂ) (t : G) (z : ℂ) :
    powerCount 5 z (rowBag (correctedList A B t)) =
      pooled (fun x => A x ^ 5) (fun x => B x ^ 5) t z := by
  rw [pooled, products, products, count_rowBag, count_rowBag, powerCount_row,
    Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  simp only [correctedList, completedRow, Sum.elim_inl, Sum.elim_inr, Option.elim_none,
    Option.elim_some, one_pow, occurrences, card_filter, mul_pow, star_pow]
  rw [add_add_add_comm, ← add_assoc]
  split <;> rfl

/-- The information on the two rows retained by the congruences. -/
structure Data (k : ℕ) (A B : G → ℂ) : Prop where
  odd : Odd k
  card : Fintype.card G = 10
  first : Inventory k (rowBag A)
  second : Inventory k (rowBag B)
  balanced : ∀ t, t ≠ 1 → ∀ a b : ℂ, a ^ 3 = b ^ 3 →
    pooled A B t a % 5 = pooled A B t b % 5

theorem data (ho : Odd k) (size : Fintype.card G = 10)
    (first : ShortRow k (rowBag A)) (second : ShortRow k (rowBag B))
    (lags : ∀ t : G, t ≠ 1 → ShortLag k A B t) :
    Data k (fun x => A x ^ 5) (fun x => B x ^ 5) := by
  refine ⟨ho, size, inventory first, inventory second, fun t ne a b same => ?_⟩
  rw [← project, ← project]
  exact congruent ho.pos (lags t ne) a b same

end ConductorDescent.SmallNorm.Time.Ten.Fibre
