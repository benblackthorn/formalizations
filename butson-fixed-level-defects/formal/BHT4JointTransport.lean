module

public import BHT4JointRelations
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.Algebra.Algebra.Hom

/- The embedding of Q5 is fixed by the caller; we extend that
   very embedding, not an unrelated abstract embedding of Joint. -/
namespace BHP3CRT.Cubic.Quintic

open BHP3CRT.Rotations

variable {F : Type} [Field F]

/-- Torsion products are exactly those with constant exponents within each triple. -/
@[expose] public def RelationLaw (r s : Label → F) : Prop :=
  ∀ a b c d e f : ℤ,
    (∃ n : ℕ, 0 < n ∧ (mono r a b c * mono s d e f)^n = 1) ↔
      (a = b ∧ b = c) ∧ (d = e ∧ e = f)

/-- Tenth powers of the three labeled roots. -/
@[expose] public def ten (r : Label → F) (i : Label) : F := (r i)^10

public theorem extend_place [IsAlgClosed F] (η : Q5 →+* F) :
    ∃ j : Joint →+* F, Function.Injective j ∧ ∀ t : Q5, j (algebraMap Q5 Joint t) = η t := by
  let : Algebra Q5 F := η.toAlgebra
  have h : (twoCubics.map (algebraMap Q5 F)).Splits :=
    IsAlgClosed.splits (k := F) _
  let g : Joint →ₐ[Q5] F := Polynomial.SplittingField.lift twoCubics h
  refine ⟨g.toRingHom, g.toRingHom.injective, ?_⟩
  intro t
  change g (algebraMap Q5 Joint t) = η t
  exact (g.commutes t).trans (congrArg (fun i : Q5 →+* F => i t) η.algebraMap_toAlgebra)

public theorem push_triple (η : Q5 →+* F) (j : Joint →+* F)
    (agree : ∀ x : Q5, j (algebraMap Q5 Joint x) = η x)
    {t : Q5} {r : Label → Joint} (T : tripleAt t r) : tripleAt (η t) (j ∘ r) := by
  unfold tripleAt at T ⊢
  constructor
  · rw [Algebra.algebraMap_self_apply]
    simpa only [Function.comp_apply, agree, map_add, map_neg, map_pow, map_div₀, map_ofNat]
      using congrArg j T.sumEq
  · rw [Algebra.algebraMap_self_apply]
    simpa only [Function.comp_apply, agree, map_add, map_neg, map_pow, map_div₀, map_ofNat, map_mul]
      using congrArg j T.pairEq
  · rw [Algebra.algebraMap_self_apply]
    simpa only [Function.comp_apply, agree, map_neg, map_pow, map_mul] using congrArg j T.prodEq

public theorem push_law (j : Joint →+* F) (inj : Function.Injective j)
    {r s : Label → Joint} (law : RelationLaw r s) : RelationLaw (j ∘ r) (j ∘ s) := by
  intro a b c d e f
  have ev : j (mono r a b c * mono s d e f) =
      mono (j ∘ r) a b c * mono (j ∘ s) d e f := by
    simp only [mono, Function.comp_apply, map_mul, map_zpow₀]
  rw [← law a b c d e f]
  constructor
  · rintro ⟨n,hn,he⟩
    refine ⟨n,hn,inj ?_⟩
    rw [map_pow, ev, he, map_one]
  · rintro ⟨n,hn,he⟩
    exact ⟨n,hn,by rw [← ev, ← map_pow, he, map_one]⟩

private theorem ten_mono (r : Label → F) (a b c : ℤ) :
    mono (ten r) a b c = (mono r a b c)^10 := by
  have commute (x : F) (u : ℤ) : (x^10)^u = (x^u)^10 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm _ u, zpow_mul, zpow_natCast]
  simp only [mono, ten, commute, mul_pow]

public theorem ten_law {r s : Label → F} (law : RelationLaw r s) :
    RelationLaw (ten r) (ten s) := by
  intro a b c d e f
  rw [ten_mono, ten_mono, ← mul_pow, ← law a b c d e f]
  constructor
  · rintro ⟨n,hn,he⟩
    exact ⟨10*n, Nat.mul_pos (by decide) hn, by rw [pow_mul, he]⟩
  · rintro ⟨n,hn,he⟩
    exact ⟨n,hn,by rw [← pow_mul, Nat.mul_comm 10 n, pow_mul, he, one_pow]⟩

private theorem flat_ten {r : Label → F}
    (prod : (r .o * r .a * r .b)^10 = 1) (a : ℤ) : mono (ten r) a a a = 1 := by
  unfold mono ten
  rw [← mul_zpow, ← mul_zpow, ← mul_pow, ← mul_pow, prod, one_zpow]

public theorem ten_exact {r s : Label → F}
    (hr : (r .o * r .a * r .b)^10 = 1) (hs : (s .o * s .a * s .b)^10 = 1)
    (law : RelationLaw r s) (a b c d e f : ℤ) :
    mono (ten r) a b c * mono (ten s) d e f = 1 ↔
      (a = b ∧ b = c) ∧ (d = e ∧ e = f) := by
  constructor
  · intro he
    exact (ten_law law a b c d e f).mp ⟨1,by decide, by rw [pow_one, he]⟩
  · rintro ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    rw [flat_ten hr, flat_ten hs, one_mul]

public theorem field_relations [IsAlgClosed F] (η : Q5 →+* F) :
    ∃ r s : Label → F, tripleAt (η z) r ∧ tripleAt ((η z)^2) s ∧
      RelationLaw r s ∧ RelationLaw (ten r) (ten s) ∧
      ∀ a b c d e f : ℤ,
        mono (ten r) a b c * mono (ten s) d e f = 1 ↔
          (a = b ∧ b = c) ∧ (d = e ∧ e = f) := by
  obtain ⟨j,inj,agree⟩ := extend_place η
  obtain ⟨r,s,T,U,H⟩ := joint_relations
  have tr := push_triple η j agree T
  have ts := push_triple η j agree U
  rw [map_pow] at ts
  have law := push_law j inj (r := r) (s := s) H
  have h : phi (z^2) = 0 := by
    rw [← rotates]
    simpa only [phi, map_add, map_pow, map_one, map_zero] using congrArg rotation equation
  have hr : ((j ∘ r) .o * (j ∘ r) .a * (j ∘ r) .b)^10 = 1 := by
    simpa only [Function.comp_apply, map_pow, map_mul, map_one]
      using congrArg j (triple_product_ten equation T)
  have hs : ((j ∘ s) .o * (j ∘ s) .a * (j ∘ s) .b)^10 = 1 := by
    simpa only [Function.comp_apply, map_pow, map_mul, map_one]
      using congrArg j (triple_product_ten h U)
  exact ⟨j ∘ r,j ∘ s,tr,ts,law,ten_law law,ten_exact hr hs law⟩

end BHP3CRT.Cubic.Quintic
