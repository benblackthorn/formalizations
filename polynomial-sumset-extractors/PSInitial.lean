module

public import PSRows
import Mathlib.Algebra.Field.ZMod

/-! Counting pairs of initial arrays by recording a basis of translated tangent vectors. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {d j k l m q E n : ℕ}

private abbrev Records (l m n : ℕ) :=
  Σ I : {s : Set (Fin l) // Nat.card s ≤ n}, I.val → V m

private theorem card_sigma_bound {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, Finite (G i)]
    {r : ℕ} (hι : Nat.card ι ≤ r) (h : ∀ i, Nat.card (G i) ≤ n) :
    Nat.card (Σ i, G i) ≤ r * n := by
  refine le_trans ?_ (Nat.mul_le_mul_right n hι)
  rw [Nat.card_sigma, Nat.card_eq_fintype_card]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans (by simp)

private theorem card_positions (l : ℕ) : Nat.card (Set (Fin l)) = 2 ^ l := by
  rw [Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin]

private theorem card_words {ι : Type} [Finite ι] (m : ℕ) :
    Nat.card (ι → V m) = 2 ^ (m * Nat.card ι) := by
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_mul]

private theorem card_records (l m n : ℕ) : Nat.card (Records l m n) ≤ 2 ^ (l + m * n) := by
  rw [pow_add, ← card_positions]
  refine card_sigma_bound (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective) ?_
  intro I
  rw [card_words]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ I.property)

private def translated (j : ℕ) (X : Fin l → V m) (T : Set (Fin l)) (i : Fin l)
    (z : V m) : Coeff m j :=
  tangent j (X i) z + if i ∈ T then values j (X i) else 0

private def recordedSpan (j : ℕ) (X : Fin l → V m) (T : Set (Fin l)) (B : Records l m n) :
    Submodule F (Coeff m j) :=
  Submodule.span F (Set.range fun i : B.1.val => translated j X T i (B.2 i))

private theorem recordedSpan_dim (j : ℕ) (X : Fin l → V m) (T : Set (Fin l))
    (B : Records l m n) : Module.finrank F (recordedSpan j X T B) ≤ n := by
  refine (finrank_range_le_card (R := F) (fun i : B.1.val => translated j X T i (B.2 i))).trans ?_
  rw [← Nat.card_eq_fintype_card]
  exact B.1.property

private def Fits (j : ℕ) (X : Fin l → V m) (T : Set (Fin l)) (I : Records l m E)
    (B : Records l m n) (Z : Fin l → V m) : Prop :=
  (∀ i : I.1.val, Z i = I.2 i) ∧
    ∀ i ∉ I.1.val, translated j X T i (Z i) ∈ recordedSpan j X T B

private theorem minimum_attained (d q : ℕ) (X Z : Fin l → V m) :
    ∃ W : Submodule F (Coeff m (d - 1)), Module.finrank F W ≤ 4 * q ∧
      (exceptionalColumns X Z W).card = exceptionCount d q X Z := by
  let S := {n : ℕ | ∃ W : Submodule F (Coeff m (d - 1)),
    Module.finrank F W ≤ 4 * q ∧ (exceptionalColumns X Z W).card = n}
  have hS : S.Nonempty := ⟨_, ⊥, by simp, rfl⟩
  exact Nat.sInf_mem hS

private theorem basis_positions (v : Fin l → Coeff m j) (s : Set (Fin l))
    (W : Submodule F (Coeff m j)) (hW : Module.finrank F W ≤ n)
    (hv : ∀ i ∈ s, v i ∈ W) :
    ∃ b : Set (Fin l), Nat.card b ≤ n ∧
      ∀ i ∈ s, v i ∈ Submodule.span F (Set.range fun t : b => v t) := by
  obtain ⟨b, hbs, _, hspan, hind⟩ :=
    exists_linearIndepOn_extension (K := F) (v := v) (linearIndepOn_empty F v)
      (Set.empty_subset s)
  refine ⟨b, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, ← finrank_span_eq_card hind.linearIndependent]
    refine (Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans hW
    rintro _ ⟨t, rfl⟩
    exact hv t (hbs t.property)
  · rw [Set.image_eq_range v b] at hspan
    intro i hi
    exact hspan ⟨i, hi, rfl⟩

/-- Record the exceptions and a basis of the translated vectors at the other positions. -/
private theorem exists_records (X Z : Fin l → V m) (hE : exceptionCount d q X Z = E) :
    ∃ (T : Set (Fin l)) (I : Records l m E) (B : Records l m (4 * q)),
      Fits (d - 1) X T I B Z := by
  obtain ⟨W, hW, hmin⟩ := minimum_attained d q X Z
  let s : Set (Fin l) := ↑(exceptionalColumns X Z W)
  have hs : Nat.card s = E := by
    simpa [s, Nat.card_eq_fintype_card] using hmin.trans hE
  let T := {i | tangent (d - 1) (X i) (Z i) ∉ W}
  let v := fun i => translated (d - 1) X T i (Z i)
  have hv : ∀ i ∈ sᶜ, v i ∈ W := by
    intro i hi
    by_cases h : i ∈ T
    · simp only [v, translated, ite_eq_left h]
      by_contra hout
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h, hout⟩)
    · simp only [v, translated, ite_eq_right h, add_zero]
      exact not_not.mp h
  obtain ⟨b, hb, hspan⟩ := basis_positions v sᶜ W hW hv
  exact ⟨T, ⟨⟨s, hs.le⟩, fun i => Z i⟩, ⟨⟨b, hb⟩, fun i => Z i⟩,
    fun _ => rfl, hspan⟩

private theorem tangent_difference (j : ℕ) (x z w : V m) :
    tangent j x (z - w) = tangent j x z - tangent j x w := by
  funext t
  simp only [tangent, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem difference_mem {X Z Y : Fin l → V m} {T : Set (Fin l)}
    {I : Records l m E} {B : Records l m n} (hZ : Fits j X T I B Z)
    (hY : Fits j X T I B Y) (i : Fin l) :
    tangent j (X i) ((Z - Y) i) ∈ recordedSpan j X T B := by
  rw [Pi.sub_apply, tangent_difference]
  by_cases hi : i ∈ I.1.val
  · rw [hZ.1 ⟨i, hi⟩, hY.1 ⟨i, hi⟩, sub_self]
    exact Submodule.zero_mem _
  · have hsub := (recordedSpan j X T B).sub_mem (hZ.2 i hi) (hY.2 i hi)
    simpa only [translated, add_sub_add_right_eq_sub] using hsub

/-- Subtracting any one solution embeds all solutions in the space of directions. -/
private theorem card_fits (X : Fin l → V m) (T : Set (Fin l)) (I : Records l m E)
    (B : Records l m n) (j : ℕ) :
    Nat.card {Z // Fits j X T I B Z} ≤
      Nat.card {Z : Fin l → V m // ∀ i, tangent j (X i) (Z i) ∈ recordedSpan j X T B} := by
  rcases isEmpty_or_nonempty {Z // Fits j X T I B Z} with hempty | ⟨⟨Y⟩⟩
  · simp
  · refine Nat.card_le_card_of_injective
      (fun Z => ⟨Z.val - Y.val, difference_mem Z.property Y.property⟩) ?_
    intro Z Z' heq
    exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val heq))

private theorem count_initial (E : ℕ)
    (hc : ∀ X : Fin l → V m, Admissible d k q X →
      ∀ W : Submodule F (Coeff m (d - 1)), Module.finrank F W ≤ 4 * q →
      Nat.card {Z : Fin l → V m // ∀ i, tangent (d - 1) (X i) (Z i) ∈ W} ≤
        2 ^ (k * l / 20)) :
    Nat.card {p : (Fin l → V m) × (Fin l → V m) //
      Admissible d k q p.1 ∧ exceptionCount d q p.1 p.2 = E} ≤
      2 ^ (m * l) * (2 ^ l * (2 ^ (l + m * E) *
        (2 ^ (l + m * (4 * q)) * 2 ^ (k * l / 20)))) := by
  let P := {p : (Fin l → V m) × (Fin l → V m) //
    Admissible d k q p.1 ∧ exceptionCount d q p.1 p.2 = E}
  let A := {X : Fin l → V m // Admissible d k q X}
  let C := Σ X : A, Σ T : Set (Fin l), Σ I : Records l m E, Σ B : Records l m (4 * q),
    {Z // Fits (d - 1) X.val T I B Z}
  choose T I B hfits using fun p : P => exists_records p.val.1 p.val.2 p.property.2
  let encode : P → C := fun p =>
    ⟨⟨p.val.1, p.property.1⟩, T p, I p, B p, p.val.2, hfits p⟩
  let arrays : C → (Fin l → V m) × (Fin l → V m) := fun ⟨X, _, _, _, Z⟩ => (X.val, Z.val)
  have hinj : Function.Injective encode := fun _ _ h => Subtype.ext (congrArg arrays h)
  have hA : Nat.card A ≤ 2 ^ (m * l) := by
    refine (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans ?_
    rw [card_words, Nat.card_fin]
  refine (Nat.card_le_card_of_injective encode hinj).trans ?_
  refine card_sigma_bound hA fun X =>
    card_sigma_bound (card_positions l).le fun T =>
    card_sigma_bound (card_records l m E) fun I =>
    card_sigma_bound (card_records l m (4 * q)) fun B =>
    (card_fits X.val T I B (d - 1)).trans ?_
  exact hc X.val X.property _ (recordedSpan_dim _ _ _ _)

/-- The minimum number of exceptions determines the cost of encoding the initial rows. -/
theorem initial_pair_bound (d : ℕ) (hd : 2 ≤ d) (hc : DirectionBound d) :
    InitialPairBound d := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨K, hK⟩ := hc
  refine ⟨K, ?_⟩
  intro a k q hk hka _ hq _ l m E
  refine (count_initial (d := j + 2) (l := l) (m := m) E (hK a k q hk hka hq)).trans ?_
  simp only [← pow_add]
  refine Nat.pow_le_pow_right (by decide) ?_
  have hcost : m * (4 * q) ≤ 4 * l := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right q (Nat.div_le_self a 100))
  omega

end PolynomialSums
