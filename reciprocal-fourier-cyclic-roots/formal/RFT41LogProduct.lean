module

public import RFT41LogLag
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic

public section

/- No Laurent slots in Plain. -/

open scoped BigOperators
namespace CyclicLocalizationFragment.LogChart
noncomputable section

variable {n : ℕ} [NeZero n]
variable {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- Label zero is product-one, not the sum of length-zero words. -/
@[expose] def words (w : G n → A) (k : G n) : A :=
  if k = 0 then (∏ i, w i) - 1 else ∑ i, Ratio.runProd w i k.val

theorem map_words (φ : A →ₐ[ℂ] B) (w : G n → A) (k : G n) :
    φ (words w k) = words (φ ∘ w) k := by
  by_cases hk : k = 0 <;> simp [words,hk,Ratio.runProd,map_sum,map_prod]

theorem full_word {M : Type*} [CommMonoid M] (w : G n → M) :
    Ratio.runProd w 0 n = ∏ i, w i := by
  unfold Ratio.runProd
  apply Finset.prod_bij (fun (i : ℕ) _ => (i : G n))
  · intro i _
    exact Finset.mem_univ _
  · intro i hi j hj e
    have h := congrArg ZMod.val e
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
      ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] at h
    exact h
  · intro i _
    exact ⟨i.val,Finset.mem_range.mpr (ZMod.val_lt i),ZMod.natCast_zmod_val i⟩
  · intro i _
    rw [zero_add]

/-- Complex polynomial ring with one variable per cyclic index. -/
abbrev PolyRaw (n : ℕ) := MvPolynomial (G n) ℂ
/-- Individual variables of the cyclic word polynomial ring. -/
@[expose] def letters (n : ℕ) : G n → PolyRaw n := MvPolynomial.X
/-- Polynomial quotient by the direct cyclic word relations. -/
abbrev Plain (n : ℕ) [NeZero n] := PolyRaw n ⧸ equations (words (letters n))

/-- Projection onto the direct cyclic word quotient. -/
@[expose] def plainπ (n : ℕ) [NeZero n] : PolyRaw n →ₐ[ℂ] Plain n :=
  Ideal.Quotient.mkₐ ℂ (equations (words (letters n)))

/-- Letter classes in the direct cyclic word algebra. -/
@[expose] def plainZ (n : ℕ) [NeZero n] := plainπ n ∘ letters n

theorem plain_rel (k : G n) : words (plainZ n) k = 0 := by
  rw [plainZ,← map_words]
  exact vanishes (words (letters n)) k

end
end CyclicLocalizationFragment.LogChart
