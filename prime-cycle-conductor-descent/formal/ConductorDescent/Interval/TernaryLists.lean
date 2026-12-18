module

public import ConductorDescent.Interval.TernaryTrace

/-!
# The two lists of candidate pairs

The first list allows exchange and two independent translates. The second
allows an independent adjoint and translate on each row. For a primitive
cube root, each list is indexed without repetition.
-/

public section

namespace ConductorDescent.Interval.Ternary

variable {ω : ℂ}

/-- Translate either of the two words by the specified amount. -/
@[expose]
noncomputable def place (ω : ℂ) (A B : Word) (b : Bool) (t : Fin 8) :
    CyclicTime 8 → ℂ :=
  fun x => row ω (if b then B else A) (x * Multiplicative.ofAdd (α := ZMod 8) t)

/-- The lists of translates in the two possible orders. -/
@[expose]
noncomputable def small (ω : ℂ) : Set (CyclicPair 8) :=
  Set.range fun x : Bool × Fin 8 × Fin 8 =>
    (place ω first second x.1 x.2.1, place ω first second (!x.1) x.2.2)

/-- A choice of the repeated word or its adjoint on each row, then two translates. -/
@[expose]
noncomputable def large (ω : ℂ) : Set (CyclicPair 8) :=
  Set.range fun x : (Bool × Fin 8) × (Bool × Fin 8) =>
    (place ω repeated reversed x.1.1 x.1.2, place ω repeated reversed x.2.1 x.2.2)

private def Separates (A B : Word) : Prop :=
  ∀ (a b : Bool) (s t : Fin 8),
    (∀ x : Fin 8, (if a then B else A) (x + s) = (if b then B else A) (x + t)) →
    a = b ∧ s = t

private theorem first_distinct : Separates first second := by
  unfold Separates
  decide

private theorem repeated_distinct : Separates repeated reversed := by
  unfold Separates
  decide

private theorem place_eq (h : IsPrimitiveRoot ω 3) {A B : Word} (sep : Separates A B)
    {a b : Bool} {s t : Fin 8} (e : place ω A B a s = place ω A B b t) : a = b ∧ s = t := by
  apply sep
  intro x
  apply Fin.ext
  apply h.pow_inj (Fin.isLt _) (Fin.isLt _)
  exact congrFun e (Multiplicative.ofAdd x)

/-- The first list has two orders and 64 translations. -/
theorem small_size (h : IsPrimitiveRoot ω 3) : (small ω).encard = 128 := by
  unfold small
  rw [Function.Injective.encard_range]
  · rw [ENat.card_eq_coe_fintype_card]
    norm_num
  · rintro ⟨a, s, t⟩ ⟨b, u, v⟩ eq
    obtain ⟨e, l⟩ := place_eq h first_distinct (congrArg Prod.fst eq)
    obtain ⟨_, r⟩ := place_eq h first_distinct (congrArg Prod.snd eq)
    exact Prod.ext e (Prod.ext l r)

/-- A translated copy of the repeated word determines both the
adjoint choice and the translation. -/
theorem repeated_injective (h : IsPrimitiveRoot ω 3) :
    Function.Injective (fun x : Bool × Fin 8 => place ω repeated reversed x.1 x.2) := by
  rintro ⟨a, s⟩ ⟨b, t⟩ eq
  obtain ⟨e, shift⟩ := place_eq h repeated_distinct eq
  exact Prod.ext e shift

/-- The second list has sixteen distinct choices per row. -/
theorem large_size (h : IsPrimitiveRoot ω 3) : (large ω).encard = 256 := by
  unfold large
  rw [Function.Injective.encard_range]
  · rw [ENat.card_eq_coe_fintype_card]
    norm_num
  · exact fun _ _ eq => Prod.ext (repeated_injective h (congrArg Prod.fst eq))
      (repeated_injective h (congrArg Prod.snd eq))

private theorem translate_place (ω : ℂ) {W A B : Word} {b : Bool}
    (h : Translate W (if b then B else A)) : ∃ t, place ω A B b t = row ω W := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, funext fun x => ?_⟩
  exact congrArg (fun j : Fin 3 => ω ^ j.val) (ht x.toAdd).symm

private theorem place_repeated (ω : ℂ) {W : Word}
    (h : Translate W repeated ∨ Translate W reversed) :
    ∃ a t, place ω repeated reversed a t = row ω W := by
  rcases h with l | r
  · exact ⟨false, translate_place ω l⟩
  · exact ⟨true, translate_place ω r⟩

/-- The colour counts and the three coincidence totals already determine
membership in the lists. The letters need not come from a ternary pair. -/
theorem covers_words {W V : Word} (ω : ℂ)
    (w₀ : count W 0 = 2) (w₁ : count W 1 = 3)
    (v₀ : count V 0 = 2) (v₁ : count V 1 = 3) (eq : key W + key V = 444) :
    (row ω W, row ω V) ∈ small ω ∨ (row ω W, row ω V) ∈ large ω := by
  rcases shapes W V w₀ w₁ v₀ v₁ eq with ⟨l, r⟩ | ⟨l, r⟩ | ⟨l, r⟩
  · obtain ⟨s, he⟩ := translate_place ω (A := first) (B := second) (b := false) l
    obtain ⟨t, hf⟩ := translate_place ω (A := first) (B := second) (b := true) r
    exact Or.inl ⟨(false, s, t), Prod.ext he hf⟩
  · obtain ⟨s, he⟩ := translate_place ω (A := first) (B := second) (b := true) l
    obtain ⟨t, hf⟩ := translate_place ω (A := first) (B := second) (b := false) r
    exact Or.inl ⟨(true, s, t), Prod.ext he hf⟩
  · obtain ⟨a, s, he⟩ := place_repeated ω l
    obtain ⟨b, t, hf⟩ := place_repeated ω r
    exact Or.inr ⟨((a, s), (b, t)), Prod.ext he hf⟩

/-- Every normalized ternary pair is in one of the two lists. -/
theorem covers (h : IsPrimitiveRoot ω 3) {P : CyclicPair 8}
    (hp : P ∈ normalizedPairs 3 (CyclicTime 8)) : P ∈ small ω ∨ P ∈ large ω := by
  rcases P with ⟨A, B⟩
  obtain ⟨W, rfl⟩ := row_of_letters h hp.1.1
  obtain ⟨V, rfl⟩ := row_of_letters h hp.1.2.1
  obtain ⟨w₀, w₁⟩ := counts h (W := W) hp.2.1
  obtain ⟨v₀, v₁⟩ := counts h (W := V) hp.2.2
  have eq := key_total h (W := W) (V := V) hp.1.2.2
  exact covers_words ω w₀ w₁ v₀ v₁ eq

end ConductorDescent.Interval.Ternary
