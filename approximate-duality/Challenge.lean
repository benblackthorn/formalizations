module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Approximate duality

The statements use finite probability laws and logarithms in bits. The binary
rectangle is a pair of affine subspaces, with a separate mass bound on each.
The Solution derives the entropy estimate (2.1) from the PFR project. None
of the compared theorems takes that estimate as a premise.
-/

public section
noncomputable section
open Classical

namespace ApproximateDuality
open scoped BigOperators
open Classical
@[expose] def bits (x : ℝ) : ℝ := Real.log x / Real.log 2

structure Law (G : Type) [Fintype G] where
  mass : G → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1
variable {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D]
@[expose] def cosetMass (p : Law G) (H : AddSubgroup G) (x : G) : ℝ :=
  ∑ z, if z - x ∈ H then p.mass z else 0
@[expose] def logSize (H : AddSubgroup G) : ℝ := bits (Nat.card H)
@[expose] def quotientEntropy (p : Law G) (H : AddSubgroup G) : ℝ :=
  -∑ x, p.mass x * bits (cosetMass p H x)
@[expose] def differenceEntropy (p : Law G) : ℝ :=
  -∑ z : G,
    let w := ∑ x, p.mass x * p.mass (x - z)
    w * bits w
@[expose] def marton : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℕ, 2 ≤ q → ∀ (F : Type) [Fintype F] [AddCommGroup F],
    (∀ x : F, q • x = 0) → ∀ p : Law F, ∃ H : AddSubgroup F,
      let h := quotientEntropy p ⊥
      let cost := K * (q : ℝ) ^ 3 * (differenceEntropy p - h)
      quotientEntropy p H ≤ cost ∧ logSize H ≤ h + cost
@[expose] def recordEntropy {I : Type} [Fintype I] (p : Law I) (rel : I → I → Prop) : ℝ :=
  -∑ x, p.mass x * bits (∑ y, if rel x y then p.mass y else 0)
@[expose] def compression : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q t : ℕ, 2 ≤ q → 1 ≤ t →
    ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
    ∀ (p : Law (Fin t → F)) (η : ℝ), 0 < η → η ≤ 1 →
    let form (z : Fin t → Fin q) (x : Fin t → F) := ∑ i, (z i).val • x i
    let h := (∑ z : Fin t → Fin q, recordEntropy p (fun x y => form z x = form z y)) /
      ((q : ℝ) ^ t)
    ∃ B : (Fin t → F) → AddSubgroup F,
      (∑ x, p.mass x * logSize (B x)) ≤ (1 + η) * h ∧
      recordEntropy p (fun x y => B x = B y ∧ ∀ i, x i - y i ∈ B x) ≤ C * (q : ℝ) ^ 3 * h / η
@[expose] def collision (p : Law G) (H : AddSubgroup G) : ℝ :=
  -bits (∑ x, p.mass x * cosetMass p H x)
@[expose] def sumMass {t : ℕ} (p : Fin t → Law G) (z : G) : ℝ :=
  ∑ xs : Fin t → G, if ∑ i, xs i = z then ∏ i, (p i).mass (xs i) else 0
@[expose] def mixing : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q t : ℕ, 2 ≤ q → 1 ≤ t →
    ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
    ∀ p : Fin t → Law F,
    let d := -bits (∑ z, (sumMass p z) ^ 2)
    let cost (B : AddSubgroup F) := logSize B + ∑ j, collision (p j) B
    (∀ B, d ≤ cost B) ∧ ∃ B, cost B ≤ C * (q : ℝ) ^ 4 * d
@[expose] def growth : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q t : ℕ, 2 ≤ q → 1 ≤ t →
    ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
    ∀ (p : Law F) (k D : ℝ), 0 < k → 0 < D →
    (∀ H : AddSubgroup F, logSize H ≤ D → k ≤ collision p H) →
    min D (t * k) / (C * (q : ℝ) ^ 4) ≤
      -bits (∑ z, (sumMass (fun _ : Fin t => p) z) ^ 2)
@[expose] def perfect (e : G → D → ℂ) : Prop :=
  (∀ x y, ‖e x y‖ = 1) ∧
  (∀ x x' y, e (x + x') y = e x y * e x' y) ∧
  (∀ x y y', e x (y + y') = e x y * e x y') ∧
  (∀ x, (∀ y, e x y = 1) → x = 0) ∧
  (∀ y, (∀ x, e x y = 1) → y = 0)
@[expose] def rectangle {A : Type} (p : Law G) (r : Law D) (e : G → D → A) (loss : ℝ) : Prop :=
  ∃ (H : AddSubgroup G) (K : AddSubgroup D) (x : G) (y : D),
    (2 : ℝ) ^ (-loss) ≤ cosetMass p H x ∧ (2 : ℝ) ^ (-loss) ≤ cosetMass r K y ∧
    ∀ z w, z - x ∈ H → w - y ∈ K → e z w = e x y
@[expose] def duality : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, 2 ≤ q →
    ∀ (F B : Type) [Fintype F] [Fintype B] [AddCommGroup F] [AddCommGroup B],
      (∀ x : F, q • x = 0) → ∀ e : F → B → ℂ, perfect e →
      ∀ (p : Law F) (r : Law B) (f : F → ℂ) (g : B → ℂ) (h : ℝ),
      let n := bits (Fintype.card F)
      (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) → 0 ≤ h → h ≤ n →
      (h < 1 → (∀ x, f x = 1) ∧ (∀ y, g y = 1)) →
      (2 : ℝ) ^ (-h) ≤
        ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖ →
      rectangle p r e ((q : ℝ) ^ C * Real.sqrt (n * h))
@[expose] def dot {n m : ℕ} (x y : Fin n → ZMod m) : ZMod m := ∑ i, x i * y i
@[expose] def binary : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (p r : Law (Fin n → ZMod 2)) (h : ℝ),
    1 ≤ n → 0 ≤ h → h ≤ n →
    (2 : ℝ) ^ (-h) ≤
      |∑ x, ∑ y, p.mass x * r.mass y * (if dot x y = 0 then 1 else -1)| →
    rectangle p r dot (C * Real.sqrt (n * h))
@[expose] def matching : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ m d N : ℕ, 2 ≤ m → 1 ≤ d →
    ∀ u v : Fin N → Fin d → ZMod m,
    (∀ i j, dot (u i) (v j) = 0 ↔ i = j) →
    (N : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ C * Real.sqrt d)
@[expose] def integerLift : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∃ c : ℝ, 0 < c ∧
    ∀ (I J : Type) [Fintype I] [Fintype J] (p : Law I) (r : Law J)
      (M : Matrix I J ℤ) (u : ℝ), 0 < u →
    (∀ (f : I → ℂ) (g : J → ℂ), (∀ i, ‖f i‖ ≤ 1) → (∀ j, ‖g j‖ ≤ 1) →
      ‖∑ i, ∑ j, (p.mass i : ℂ) * r.mass j * f i * g j *
        (if M i j % 2 = 0 then 1 else -1)‖ ≤ (2 : ℝ) ^ (-u)) →
    (∃ (s : I → ℤ) (t : J → ℤ),
      ρ ≤ ∑ i, ∑ j, if M i j = s i + t j then p.mass i * r.mass j else 0) →
    c * u ^ 2 ≤ ((M.map (fun a => (a : ℚ))).rank : ℝ)
@[expose] def repeatedMass {k : ℕ} (p : Fin k → Law G) (t : ℕ) (z : G) : ℝ :=
  ∑ xs : Fin t → G, if ∑ j, xs j = z then ∏ j, sumMass p (xs j) else 0
@[expose] def repetition : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q k t : ℕ, 2 ≤ q → 1 ≤ k → 1 ≤ t →
    ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
    ∀ (p : Fin k → Law F) (s : ℝ), 1 ≤ s →
    let cost (r : ℝ) (B : AddSubgroup F) := logSize B + r * ∑ i, collision (p i) B
    let a := 1 - C * (2 : ℝ) ^ (-(t : ℝ) / ((q : ℝ) ^ C * s))
    let d := -bits (∑ z, (repeatedMass p t z) ^ 2)
    (∃ B, ∀ z, repeatedMass p t z ≤ (2 : ℝ) ^ (-(a * cost s B))) ∧
    (∃ z, (2 : ℝ) ^ (-d) ≤ repeatedMass p t z) ∧ (∀ B, d ≤ cost t B)

end ApproximateDuality

namespace ApproximateDuality.Families
@[expose] def points : Prop :=
  ∀ (n : ℕ) (p r : Law (Fin n → ZMod 2)),
    ((∃ x : Fin n → ZMod 2, ∀ x', p.mass x' ≤ p.mass x) ∧
      (∃ y : Fin n → ZMod 2, ∀ y', r.mass y' ≤ r.mass y) ∧
      (∀ x y : Fin n → ZMod 2, (∀ x', p.mass x' ≤ p.mass x) → (∀ y', r.mass y' ≤ r.mass y) →
        (2 : ℝ) ^ (-(n : ℝ)) ≤ p.mass x ∧ (2 : ℝ) ^ (-(n : ℝ)) ≤ r.mass y) ∧
      ∀ h : ℝ, (n : ℝ) ≤ h → rectangle p r dot (Real.sqrt (n * h))) ∧
    (1 ≤ |∑ x, ∑ y, p.mass x * r.mass y * (if dot x y = 0 then 1 else -1)| →
      (∃ c : ZMod 2, ∀ x y, 0 < p.mass x → 0 < r.mass y → dot x y = c) ∧
        rectangle p r dot 0)
@[expose] def sets : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ (n : ℕ) (S T : Finset (Fin n → ZMod 2)) (h : ℝ), 1 ≤ n → S.Nonempty → T.Nonempty →
    0 ≤ h →
    (2 : ℝ) ^ (-h) ≤
      |∑ x ∈ S, ∑ y ∈ T, (if dot x y = 0 then (1 : ℝ) else -1)| / (S.card * T.card) →
    ∃ (H K : AddSubgroup (Fin n → ZMod 2)) (x y : Fin n → ZMod 2),
      (2 : ℝ) ^ (-(C * Real.sqrt (n * h))) ≤
        ((S.filter (fun z => z - x ∈ H)).card : ℝ) / S.card ∧
      (2 : ℝ) ^ (-(C * Real.sqrt (n * h))) ≤
        ((T.filter (fun w => w - y ∈ K)).card : ℝ) / T.card ∧
      ∀ z w, z - x ∈ H → w - y ∈ K → dot z w = dot x y
@[expose] def trivialMatching : Prop :=
  ∀ m d N : ℕ, 2 ≤ m → 1 ≤ N → ∀ u v : Fin N → Fin d → ZMod m,
    (∀ i j, dot (u i) (v j) = 0 ↔ i = j) →
    Function.Injective u ∧ bits N ≤ d * bits m
@[expose] def matchingCrossover : Prop :=
  ∀ (m d : ℕ) (C : ℝ), 2 ≤ m → (m : ℝ) ^ (2 * C) / bits m ^ 2 < d →
    (m : ℝ) ^ C * Real.sqrt d < d * bits m
@[expose] def fixed : Prop :=
  (∀ (m d : ℕ) (C : ℝ) (u v : Fin 0 → Fin d → ZMod m),
      (∀ i j, dot (u i) (v j) = 0 ↔ i = j) ∧
        ((0 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ C * Real.sqrt d)) ∧
    ((∀ m : ℕ, 2 ≤ m → ∃ A : ℝ, 0 < A ∧ ∀ d N : ℕ, 1 ≤ N →
        ∀ u v : Fin N → Fin d → ZMod m, (∀ i j, dot (u i) (v j) = 0 ↔ i = j) →
        bits N ≤ A * Real.sqrt d) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ m d N : ℕ, 2 ≤ m → 1 ≤ d →
        (m : ℝ) ≤ (d : ℝ) ^ δ → 1 ≤ N → ∀ u v : Fin N → Fin d → ZMod m,
        (∀ i j, dot (u i) (v j) = 0 ↔ i = j) → bits N ≤ (d : ℝ) ^ (1 / 2 + ε)))

end ApproximateDuality.Families

namespace ApproximateDuality.Growth
@[expose] def mixLower : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommGroup G] (t : ℕ) (p : Fin t → Law G) (B : AddSubgroup G),
    -bits (∑ z, (sumMass p z) ^ 2) ≤ logSize B + ∑ j, collision (p j) B
@[expose] def rateOrder : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommGroup G] (k : ℕ) (p : Fin k → Law G) (t : ℕ),
    -bits (⨆ z, repeatedMass p t z) ≤ -bits (∑ z, (repeatedMass p t z) ^ 2)
@[expose] def rateUpper : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommGroup G] (k : ℕ) (p : Fin k → Law G) (t : ℕ),
    -bits (∑ z, (repeatedMass p t z) ^ 2) ≤
      ⨅ B : AddSubgroup G, (logSize B + (t : ℝ) * ∑ i, collision (p i) B)
@[expose] def accuracy : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q k t : ℕ, 2 ≤ q → 1 ≤ k →
    ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
    ∀ (p : Fin k → Law F) (s ε : ℝ), 1 ≤ s → 0 < ε → ε < 1 →
    (q : ℝ) ^ C * s * bits (2 / ε) ≤ t →
    (1 - ε) * (⨅ B : AddSubgroup F, (logSize B + s * ∑ i, collision (p i) B)) ≤
      -bits (⨆ z, repeatedMass p t z)
@[expose] def oneBit : Prop :=
  ∀ s : ℝ, 2 ≤ s → ∀ p : Fin 1 → Law (ZMod 2), (p 0).mass 1 = 1 / (2 * s) →
    (⨅ B : AddSubgroup (ZMod 2), (logSize B + s * ∑ i, collision (p i) B)) = 1 ∧
    (1 - 1 / s + 1 / (2 * s ^ 2)) ^ s ≤ Real.exp (-3 / 4) ∧ Real.exp (-3 / 4) < 1 / 2 ∧
    1 / s ≤ -bits (1 - 1 / s) ∧ -bits (1 - 1 / s) ≤ 2 / s ∧
    ∀ t : ℕ, repeatedMass p t 0 - repeatedMass p t 1 = (1 - 1 / s) ^ t ∧
      (⨅ B : AddSubgroup (ZMod 2), (logSize B + s * ∑ i, collision (p i) B)) -
          -bits (⨆ z, repeatedMass p t z) = bits (1 + (1 - 1 / s) ^ t) ∧
      ∀ ε : ℝ, 0 < ε →
        (1 - ε) * (⨅ B : AddSubgroup (ZMod 2), (logSize B + s * ∑ i, collision (p i) B)) ≤
          -bits (⨆ z, repeatedMass p t z) →
        s * bits (1 / ε) / 2 ≤ t
@[expose] def products : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommGroup G] (k : ℕ) (p : Fin k → Law G) (s : ℝ), 1 ≤ s →
    ∀ (N : ℕ) (P : Fin k → Law (Fin N → G)), (∀ i x, (P i).mass x = ∏ j, (p i).mass (x j)) →
    (⨅ B : AddSubgroup (Fin N → G), (logSize B + s * ∑ i, collision (P i) B)) =
      (N : ℝ) * ⨅ B : AddSubgroup G, (logSize B + s * ∑ i, collision (p i) B)

end ApproximateDuality.Growth

namespace ApproximateDuality.Noise
@[expose] def weights : Prop :=
  ∀ p r : Law (ZMod 2), (∀ x, p.mass x = 1 / 2) → (∀ y, r.mass y = if y = 1 then 1 else 0) →
    let χ : ZMod 2 → ZMod 2 → ℂ := fun x y => if x * y = 0 then 1 else -1
    let f : ZMod 2 → ℂ := fun x => if x = 0 then 1 else -1
    let g : ZMod 2 → ℂ := fun _ => 1
    perfect χ ∧ (∀ x, ‖f x‖ ≤ 1) ∧ (∀ y, ‖g y‖ ≤ 1) ∧
      ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * χ x y‖ = 1 ∧
      rectangle p r χ 1 ∧
      ∀ (L : ℝ) (H K : AddSubgroup (ZMod 2)) (x₀ y₀ : ZMod 2),
        (2 : ℝ) ^ (-L) ≤ cosetMass p H x₀ → 0 < cosetMass r K y₀ →
        (∀ z w, z - x₀ ∈ H → w - y₀ ∈ K → χ z w = χ x₀ y₀) → 1 ≤ L
@[expose] def modulus : Prop :=
  (∀ (m d : ℕ) [NeZero m],
    (∀ x : Fin d → ZMod m, m • x = 0) ∧ bits (Fintype.card (Fin d → ZMod m)) = d * bits m) ∧
  (∃ C : ℝ, 1 ≤ C ∧ ∀ (m d : ℕ) [NeZero m], 2 ≤ m →
    let χ : (Fin d → ZMod m) → (Fin d → ZMod m) → ℂ := fun x y =>
      Complex.exp (2 * Real.pi * Complex.I * ((dot x y).val : ℂ) / m)
    let n : ℝ := d * bits m
    ∀ (p r : Law (Fin d → ZMod m)) (f g : (Fin d → ZMod m) → ℂ) (h : ℝ),
      (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) → 0 ≤ h → h ≤ n →
      (h < 1 → (∀ x, f x = 1) ∧ (∀ y, g y = 1)) →
      (2 : ℝ) ^ (-h) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * χ x y‖ →
      rectangle p r dot ((m : ℝ) ^ C * Real.sqrt (n * h)))
@[expose] def crossover : Prop :=
  (∀ (F : Type) [Fintype F] [AddCommGroup F] (p : Law F),
    (∀ x, p.mass x = 1 / (Fintype.card F : ℝ)) →
      ∀ x, cosetMass p ⊥ x = (2 : ℝ) ^ (-bits (Fintype.card F))) ∧
  (∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, 2 ≤ q →
    ∀ (F B : Type) [Fintype F] [Fintype B] [AddCommGroup F] [AddCommGroup B],
      (∀ x : F, q • x = 0) → ∀ e : F → B → ℂ, perfect e →
      ∀ (p : Law F) (r : Law B) (f : F → ℂ) (g : B → ℂ) (h : ℝ),
      let n := bits (Fintype.card F)
      (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) → 0 ≤ h →
      (h < 1 → (∀ x, f x = 1) ∧ (∀ y, g y = 1)) →
      (2 : ℝ) ^ (-h) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖ →
      (q : ℝ) ^ (2 * C) * h < n →
      (q : ℝ) ^ C * Real.sqrt (n * h) < n ∧
        rectangle p r e ((q : ℝ) ^ C * Real.sqrt (n * h)))
@[expose] def independentAddition : Prop :=
  (∀ (Ω G : Type) [Fintype Ω] [Fintype G] [AddCommGroup G] (P : Law Ω) (A B C : Ω → G),
    (∀ a b c, (∑ ω, if A ω = a ∧ B ω = b ∧ C ω = c then P.mass ω else 0) =
      (∑ ω, if A ω = a then P.mass ω else 0) * (∑ ω, if B ω = b then P.mass ω else 0) *
        (∑ ω, if C ω = c then P.mass ω else 0)) →
    let H := fun X : Ω → G => recordEntropy P (fun ω ω' => X ω = X ω')
    H (fun ω => A ω + B ω + C ω) - H (fun ω => A ω + B ω) ≤
      H (fun ω => A ω + C ω) - H A) ∧
  (∀ (Ω G σ : Type) [Fintype Ω] [Fintype G] [AddCommGroup G] [Fintype σ] (P : Law Ω)
    (A B C : Ω → G) (S : Ω → σ),
    (∀ a b c s, (∑ ω, if A ω = a ∧ B ω = b ∧ C ω = c ∧ S ω = s then P.mass ω else 0) *
        (∑ ω, if S ω = s then P.mass ω else 0) ^ 2 =
      (∑ ω, if A ω = a ∧ S ω = s then P.mass ω else 0) *
        (∑ ω, if B ω = b ∧ S ω = s then P.mass ω else 0) *
        (∑ ω, if C ω = c ∧ S ω = s then P.mass ω else 0)) →
    let HS := fun X : Ω → G => recordEntropy P (fun ω ω' => X ω = X ω' ∧ S ω = S ω') -
      recordEntropy P (fun ω ω' => S ω = S ω')
    HS (fun ω => A ω + B ω + C ω) - HS (fun ω => A ω + B ω) ≤
      HS (fun ω => A ω + C ω) - HS A)
@[expose] def dilate : Prop :=
  (∀ (Ω G : Type) [Fintype Ω] [Fintype G] [AddCommGroup G] (P : Law Ω) (ν : Law G)
    (A B C : Ω → G),
    (∀ a b c, (∑ ω, if A ω = a ∧ B ω = b ∧ C ω = c then P.mass ω else 0) =
      ν.mass a * ν.mass b * ν.mass c) →
    let H := fun X : Ω → G => recordEntropy P (fun ω ω' => X ω = X ω')
    let Δ := differenceEntropy ν - quotientEntropy ν ⊥
    H (fun ω => A ω - 2 • B ω) + H C ≤ H (fun ω => A ω - B ω - C ω) + H (fun ω => C ω - B ω) ∧
      H (fun ω => A ω - B ω - C ω) + H (fun ω => C ω - B ω) ≤
        2 * quotientEntropy ν ⊥ + 3 * Δ) ∧
  (∀ (Ω G : Type) [Fintype Ω] [Fintype G] [AddCommGroup G] (P : Law Ω) (ν : Law G)
    (A B : Ω → G),
    (∀ a b, (∑ ω, if A ω = a ∧ B ω = b then P.mass ω else 0) = ν.mass a * ν.mass b) →
    recordEntropy P (fun ω ω' => A ω - 2 • B ω = A ω' - 2 • B ω') ≤
      quotientEntropy ν ⊥ + 3 * (differenceEntropy ν - quotientEntropy ν ⊥))
@[expose] def blocks : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommGroup G] (k a : ℕ) (p : Fin k → Law G),
    let L : Fin (2 * a * k + (a * k + a * k)) → Law G :=
      Fin.append (fun i : Fin (2 * a * k) => p i.modNat)
        (Fin.append (fun i : Fin (a * k) => p i.modNat) (fun i : Fin (a * k) => p i.modNat))
    let D := fun (i : Fin (2 * a * k + (a * k + a * k))) (z : G) =>
      ∑ x, (L i).mass x * (L i).mass (x - z)
    let E := ∑ w : Fin (2 * a * k + (a * k + a * k)) → G,
      if ∑ i, w i = 0 then ∏ i, D i (w i) else 0
    let d := -bits (∑ z, repeatedMass p (4 * a) z ^ 2)
    let da := -bits (∑ z, repeatedMass p a z ^ 2)
    let e := d - da
    ∀ P : Law (Fin (2 * a * k + (a * k + a * k)) → G),
      (∀ w, P.mass w = (if ∑ i, w i = 0 then ∏ i, D i (w i) else 0) / E) →
    let Z := fun (w : Fin (2 * a * k + (a * k + a * k)) → G) (i : Fin (2 * a * k)) =>
      w (Fin.castAdd (a * k + a * k) i)
    let Y₁ := fun w : Fin (2 * a * k + (a * k + a * k)) → G =>
      ∑ i : Fin (a * k), w (Fin.natAdd (2 * a * k) (Fin.castAdd (a * k) i))
    let Y₂ := fun w : Fin (2 * a * k + (a * k + a * k)) → G =>
      ∑ i : Fin (a * k), w (Fin.natAdd (2 * a * k) (Fin.natAdd (a * k) i))
    let S := fun w : Fin (2 * a * k + (a * k + a * k)) → G => ∑ i, Z w i
    let H := fun X : (Fin (2 * a * k + (a * k + a * k)) → G) → G =>
      recordEntropy P (fun w w' => X w = X w')
    let H₁₂ := recordEntropy P (fun w w' => Y₁ w = Y₁ w' ∧ Y₂ w = Y₂ w')
    let H₁S := recordEntropy P (fun w w' => Y₁ w = Y₁ w' ∧ S w = S w')
    let I := H Y₁ + H Y₂ - H₁₂
    E = (2 : ℝ) ^ (-d) ∧
    (∀ w, 0 < P.mass w → Y₁ w + Y₂ w = -S w) ∧
    (∀ z y₁ y₂ s,
      (∑ w, if Z w = z ∧ Y₁ w = y₁ ∧ Y₂ w = y₂ ∧ S w = s then P.mass w else 0) *
          (∑ w, if S w = s then P.mass w else 0) =
        (∑ w, if Z w = z ∧ S w = s then P.mass w else 0) *
          (∑ w, if Y₁ w = y₁ ∧ Y₂ w = y₂ ∧ S w = s then P.mass w else 0)) ∧
    (∀ y₁ y₂, (∑ w, if Y₁ w = y₁ ∧ Y₂ w = y₂ then P.mass w else 0) ≤ (2 : ℝ) ^ (d - 3 * da)) ∧
    2 * d - 3 * e ≤ H₁₂ ∧ d - 3 * e ≤ H₁S - H S ∧ d - 3 * e ≤ H Y₁ ∧ d - 3 * e ≤ H Y₂ ∧
    I ≤ 3 * e ∧
    ∀ ν : G → Law G,
      (∀ s y, (ν s).mass y * (∑ w, if S w = s then P.mass w else 0) =
        ∑ w, if Y₁ w = y ∧ S w = s then P.mass w else 0) →
      ∑ s, (∑ w, if S w = s then P.mass w else 0) *
          (differenceEntropy (ν s) - quotientEntropy (ν s) ⊥) ≤
        6 * I + 4 * H S - 2 * H Y₁ - 2 * H Y₂ ∧
      6 * I + 4 * H S - 2 * H Y₁ - 2 * H Y₂ ≤ 18 * e
@[expose] def digits : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommGroup G] (k a : ℕ) (p : Fin k → Law G),
    let L : Fin (2 * a * k + (a * k + a * k)) → Law G :=
      Fin.append (fun i : Fin (2 * a * k) => p i.modNat)
        (Fin.append (fun i : Fin (a * k) => p i.modNat) (fun i : Fin (a * k) => p i.modNat))
    let D := fun (i : Fin (2 * a * k + (a * k + a * k))) (z : G) =>
      ∑ x, (L i).mass x * (L i).mass (x - z)
    let E := ∑ w : Fin (2 * a * k + (a * k + a * k)) → G,
      if ∑ i, w i = 0 then ∏ i, D i (w i) else 0
    let d := -bits (∑ z, repeatedMass p (4 * a) z ^ 2)
    let e := d - -bits (∑ z, repeatedMass p a z ^ 2)
    ∀ P : Law (Fin (2 * a * k + (a * k + a * k)) → G),
      (∀ w, P.mass w = (if ∑ i, w i = 0 then ∏ i, D i (w i) else 0) / E) →
    let Z := fun (w : Fin (2 * a * k + (a * k + a * k)) → G) (i : Fin (2 * a * k)) =>
      w (Fin.castAdd (a * k + a * k) i)
    let Y₁ := fun w : Fin (2 * a * k + (a * k + a * k)) → G =>
      ∑ i : Fin (a * k), w (Fin.natAdd (2 * a * k) (Fin.castAdd (a * k) i))
    let S := fun w : Fin (2 * a * k + (a * k + a * k)) → G => ∑ i, Z w i
    let HS := fun X : (Fin (2 * a * k + (a * k + a * k)) → G) → G =>
      recordEntropy P (fun w w' => X w = X w' ∧ S w = S w') -
        recordEntropy P (fun w w' => S w = S w')
    ∀ (q : ℕ) (c : Fin (2 * a * k) → Fin q),
      let T := fun w : Fin (2 * a * k + (a * k + a * k)) → G => ∑ i, (c i).val • Z w i
      HS T ≤ HS (fun w => T w + Y₁ w) ∧
        HS (fun w => T w + Y₁ w) ≤ d + 57 * Nat.clog 2 q * e
@[expose] def dependent : Prop :=
  ∃ p : Law (ZMod 2), p.mass 1 = 1 / 4 ∧
    let μ : ZMod 2 → ℝ := fun z => ∑ x, p.mass x * p.mass (x - z)
    let J : ZMod 2 → ZMod 2 → ℝ := fun a b => ∑ d₁, ∑ d₂, ∑ d₃, ∑ d₄,
      if d₁ + d₂ + d₃ + d₄ = 0 ∧ d₃ = a ∧ d₄ = b then μ d₁ * μ d₂ * μ d₃ * μ d₄ else 0
    let R : ℝ := ∑ d₁, ∑ d₂, ∑ d₃, ∑ d₄,
      if d₁ + d₂ + d₃ + d₄ = 0 then μ d₁ * μ d₂ * μ d₃ * μ d₄ else 0
    (μ 0 = 5 / 8 ∧ μ 1 = 3 / 8) ∧ (R = 1028 / 2048 ∧ 0 < R) ∧
    (J 0 0 = 425 / 2048 ∧ J 0 1 = 225 / 2048 ∧ J 1 0 = 225 / 2048 ∧ J 1 1 = 153 / 2048) ∧
    (∑ a, ∑ b, J a b / R = 1) ∧
    J 0 0 / R * (J 1 1 / R) - J 0 1 / R * (J 1 0 / R) = (30 / 257) ^ 2 ∧
    ¬ ∀ a b, J a b / R = (∑ b', J a b' / R) * ∑ a', J a' b / R

end ApproximateDuality.Noise

namespace ApproximateDuality.Pairing
@[expose] def slopeImage : Prop :=
  ∀ (G G' : Type) [Fintype G] [Fintype G'] [AddCommGroup G] [AddCommGroup G'] (φ : G →+ G'),
    Function.Surjective φ → ∀ (p : Law G) (P : Law G'),
    (∀ y, P.mass y = ∑ x, if φ x = y then p.mass x else 0) →
    (∀ (B : AddSubgroup G') (x : G),
      cosetMass P B (φ x) = cosetMass p (B.comap φ) x ∧ (B.comap φ).index = B.index) ∧
    ∀ α : ℝ, 0 < α → α ≤ 1 →
      (∀ (A : AddSubgroup G) (x : G), cosetMass p A x ≤ (A.index : ℝ) ^ (-α)) →
      ∀ (B : AddSubgroup G') (y : G'), cosetMass P B y ≤ (B.index : ℝ) ^ (-α)
@[expose] def slopeEntropy : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommGroup G] (p : Law G) (α : ℝ), 0 < α → α ≤ 1 →
    (∀ (A : AddSubgroup G) (x : G), cosetMass p A x ≤ (A.index : ℝ) ^ (-α)) →
    ∀ B : AddSubgroup G, α * (bits (Fintype.card G) - logSize B) ≤ collision p B
@[expose] def binaryShortcut : Prop :=
  ∃ C' : ℝ, 1 ≤ C' ∧ ∀ (G : Type) [Fintype G] [AddCommGroup G],
    (∀ x : G, 2 • x = 0) → ∀ (p : Law G) (α : ℝ), 0 < α → α ≤ 1 →
    (∀ (A : AddSubgroup G) (x : G), cosetMass p A x ≤ (A.index : ℝ) ^ (-α)) →
    ∀ t : ℕ, 6 * C' / α ≤ t →
      3 * bits (Fintype.card G) / 4 ≤ -bits (∑ z, sumMass (fun _ : Fin t => p) z ^ 2)
@[expose] def moments : Prop :=
  ∀ (G D : Type) [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D] (e : G → D → ℂ),
    perfect e → ∀ (p : Law G) (r : Law D) (f : G → ℂ) (g : D → ℂ),
    (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) → ∀ a b : ℕ, 0 < a → Even a → 0 < b → Even b →
    let n := bits (Fintype.card G)
    let β := ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖
    let H₂X := -bits (∑ z, sumMass (fun _ : Fin a => p) z ^ 2)
    let H₂Y := -bits (∑ w, sumMass (fun _ : Fin b => r) w ^ 2)
    let lawA : G → ℝ := fun z =>
      ∑ x, sumMass (fun _ : Fin (a / 2) => p) x * sumMass (fun _ : Fin (a / 2) => p) (x - z)
    let lawB : D → ℝ := fun w =>
      ∑ y, sumMass (fun _ : Fin (b / 2) => r) y * sumMass (fun _ : Fin (b / 2) => r) (y - w)
    let EχAB : ℂ := ∑ z, ∑ w, (lawA z : ℂ) * lawB w * e z w
    EχAB = ((‖EχAB‖ : ℝ) : ℂ) ∧ β ^ (a * b) ≤ ‖EχAB‖ ∧
      ‖EχAB‖ ≤ (2 : ℝ) ^ ((n - H₂X - H₂Y) / 2)
@[expose] def jensen : Prop :=
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ q : ℕ, 2 ≤ q →
    ∀ (G D : Type) [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D],
    (∀ x : G, q • x = 0) → ∀ e : G → D → ℂ, perfect e →
    ∀ (p : Law G) (r : Law D) (f : G → ℂ) (g : D → ℂ), (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) →
    ∀ α₁ α₂ : ℝ, 0 < α₁ → α₁ ≤ 1 → 0 < α₂ → α₂ ≤ 1 →
    (∀ (A : AddSubgroup G) (x : G), cosetMass p A x ≤ (A.index : ℝ) ^ (-α₁)) →
    (∀ (B : AddSubgroup D) (y : D), cosetMass r B y ≤ (B.index : ℝ) ^ (-α₂)) →
    ∀ t₁ t₂ : ℕ, Even t₁ → Even t₂ → (q : ℝ) ^ C₀ / α₁ ≤ t₁ → (q : ℝ) ^ C₀ / α₂ ≤ t₂ →
    let β := ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖
    let lawA : G → ℝ := fun z =>
      ∑ x, sumMass (fun _ : Fin (t₁ / 2) => p) x * sumMass (fun _ : Fin (t₁ / 2) => p) (x - z)
    let lawB : D → ℝ := fun w =>
      ∑ y, sumMass (fun _ : Fin (t₂ / 2) => r) y * sumMass (fun _ : Fin (t₂ / 2) => r) (y - w)
    let χAB : ℂ := ∑ z, ∑ w, (lawA z : ℂ) * lawB w * e z w
    χAB = ((‖χAB‖ : ℝ) : ℂ) ∧ β ^ (t₁ * t₂) ≤ ‖χAB‖ ∧
      ‖χAB‖ ≤ (2 : ℝ) ^ (-bits (Fintype.card G) / 4)
@[expose] def lengthad : Prop :=
  ∀ (q : ℕ) (C₀ h n : ℝ), 2 ≤ q → 0 ≤ C₀ → 1 ≤ h → h ≤ n →
    let α := (q : ℝ) ^ (C₀ + 4) * Real.sqrt (h / n)
    α < 1 → ∀ t : ℕ, Even t → (q : ℝ) ^ C₀ / α ≤ t →
    (∀ t' : ℕ, Even t' → (q : ℝ) ^ C₀ / α ≤ t' → t ≤ t') →
    (t : ℝ) ≤ 3 * (q : ℝ) ^ C₀ / α ∧ (t : ℝ) ≤ Real.sqrt (n / h) / 4 ∧
      4 * (h + 1) * (t : ℝ) ^ 2 ≤ n / 2
@[expose] def descent : Prop :=
  ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ C₃ : ℝ, 1 ≤ C₃ ∧ ∀ q : ℕ, 2 ≤ q →
    ∀ (G D : Type) [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D],
    (∀ x : G, q • x = 0) → ∀ e : G → D → ℂ, perfect e →
    ∀ (p : Law G) (r : Law D) (f : G → ℂ) (g : D → ℂ) (h : ℝ),
    (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) → 1 ≤ h →
    (2 : ℝ) ^ (-h) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖ →
    let n := bits (Fintype.card G)
    let α := (q : ℝ) ^ (C₀ + 4) * Real.sqrt (h / n)
    (h ≤ n → α < 1 →
      ∃ (U : AddSubgroup G) (V : AddSubgroup D) (x₀ : G) (y₀ : D) (u : Law U) (v : Law V),
        (2 : ℝ) ^ (-(h + 3 + α * n)) ≤ cosetMass p U x₀ ∧
        (2 : ℝ) ^ (-(h + 3 + α * n)) ≤ cosetMass r V y₀ ∧
        (∀ z : U, (2 : ℝ) ^ (-(h + 3 + α * n)) * u.mass z ≤ p.mass (x₀ + z)) ∧
        (∀ w : V, (2 : ℝ) ^ (-(h + 3 + α * n)) * v.mass w ≤ r.mass (y₀ + w)) ∧
        (∀ (A : AddSubgroup U) (z : U), cosetMass u A z ≤ (A.index : ℝ) ^ (-α)) ∧
        (∀ (B : AddSubgroup V) (w : V), cosetMass v B w ≤ (B.index : ℝ) ^ (-α)) ∧
        (2 : ℝ) ^ (-(h + 1)) ≤ ‖∑ z : U, ∑ w : V, (u.mass z : ℂ) * v.mass w *
          f (x₀ + z) * g (y₀ + w) * e (x₀ + z) (y₀ + w)‖ ∧
        ∃ (G' D' : Type) (_ : Fintype G') (_ : Fintype D') (_ : AddCommGroup G')
          (_ : AddCommGroup D') (π : U →+ G') (ρ : V →+ D') (E : G' → D' → ℂ)
          (P : Law G') (R : Law D') (f' : G' → ℂ) (g' : D' → ℂ),
          Function.Surjective π ∧ Function.Surjective ρ ∧
          (∀ z : U, π z = 0 ↔ ∀ w : V, e z w = 1) ∧
          (∀ w : V, ρ w = 0 ↔ ∀ z : U, e z w = 1) ∧
          (∀ (z : U) (w : V), E (π z) (ρ w) = e z w) ∧ perfect E ∧
          (∀ a, P.mass a = ∑ z, if π z = a then u.mass z else 0) ∧
          (∀ b, R.mass b = ∑ w, if ρ w = b then v.mass w else 0) ∧
          (∀ (A : AddSubgroup G') (a : G'), cosetMass P A a ≤ (A.index : ℝ) ^ (-α)) ∧
          (∀ (B : AddSubgroup D') (b : D'), cosetMass R B b ≤ (B.index : ℝ) ^ (-α)) ∧
          (∀ a, ‖f' a‖ ≤ 1) ∧ (∀ b, ‖g' b‖ ≤ 1) ∧
          ∑ a, ∑ b, (P.mass a : ℂ) * R.mass b * f' a * g' b * E a b =
            ∑ z : U, ∑ w : V, (u.mass z : ℂ) * v.mass w *
              f (x₀ + z) * g (y₀ + w) * e (x₀ + z) (y₀ + w) ∧
          bits (Fintype.card G') ≤ n / 2) ∧
    rectangle p r e ((q : ℝ) ^ C₃ * Real.sqrt (n * h))
@[expose] def nearUnit : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, 2 ≤ q →
    ∀ (G D : Type) [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D],
    (∀ x : G, q • x = 0) → ∀ e : G → D → ℂ, perfect e → ∀ (p : Law G) (r : Law D) (h : ℝ),
    let n := bits (Fintype.card G)
    0 ≤ h → h < 1 → h ≤ n →
    (2 : ℝ) ^ (-h) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * e x y‖ →
    (h = 0 → ∀ (x x' : G) (y y' : D), 0 < p.mass x → 0 < p.mass x' → 0 < r.mass y →
      0 < r.mass y' → e x y = e x' y') ∧
    rectangle p r e ((q : ℝ) ^ C * Real.sqrt (n * h))
@[expose] def weightedSmall : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, 2 ≤ q →
    ∀ (G D : Type) [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D],
    (∀ x : G, q • x = 0) → ∀ e : G → D → ℂ, perfect e →
    ∀ (p : Law G) (r : Law D) (f : G → ℂ) (g : D → ℂ) (h : ℝ),
    let L := (q : ℝ) ^ C * Real.sqrt (bits (Fintype.card G) * h)
    (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) →
    (2 : ℝ) ^ (-h) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖ →
    (1 ≤ h → rectangle p r e L) ∧ (0 < h → h < 1 → rectangle p r e (2 * L + bits q))

end ApproximateDuality.Pairing

namespace ApproximateDuality.Rank
@[expose] def parityRank : Prop :=
  ∀ n : ℕ,
    (∃ M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℤ,
        (∀ x y, (M x y : ZMod 2) = dot x y) ∧ (M.map (fun a => (a : ℚ))).rank = n) ∧
      ∀ M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℤ,
        (∀ x y, (M x y : ZMod 2) = dot x y) → n ≤ (M.map (fun a => (a : ℚ))).rank
@[expose] def sharp : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (h : ℝ), 1 ≤ n → 0 ≤ h → h ≤ n →
    ∀ p r : Law (Fin n → ZMod 2),
      (∀ x, p.mass x =
        ∏ i, if x i = 0 then 1 - Real.sqrt (h / n) / 4 else Real.sqrt (h / n) / 4) →
      (∀ y, r.mass y =
        ∏ i, if y i = 0 then 1 - Real.sqrt (h / n) / 4 else Real.sqrt (h / n) / 4) →
      ∑ x, ∑ y, p.mass x * r.mass y * (if dot x y = 0 then 1 else -1) =
          (1 - 2 * (Real.sqrt (h / n) / 4) ^ 2) ^ n ∧
        (2 : ℝ) ^ (-h) ≤ (1 - 2 * (Real.sqrt (h / n) / 4) ^ 2) ^ n ∧
        ∀ (A B : Finset (Fin n → ZMod 2)) (L : ℝ),
          (∃ b : ZMod 2, ∀ x ∈ A, ∀ y ∈ B, dot x y = b) →
          (2 : ℝ) ^ (-L) ≤ ∑ x ∈ A, p.mass x → (2 : ℝ) ^ (-L) ≤ ∑ y ∈ B, r.mass y →
          c * Real.sqrt (n * h) ≤ L
@[expose] def layer : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S : Finset (Fin n → ZMod 2),
    (∀ x, x ∈ S ↔ (Finset.univ.filter fun i => x i ≠ 0).card = ⌊Real.sqrt n / 3⌋₊) →
    (7 : ℝ) / 9 ≤
        |∑ x ∈ S, ∑ y ∈ S, (if dot x y = 0 then (1 : ℝ) else -1)| / (S.card * S.card) ∧
      ∀ A B : Finset (Fin n → ZMod 2), (∃ b : ZMod 2, ∀ x ∈ A, ∀ y ∈ B, dot x y = b) →
        (min (A ∩ S).card (B ∩ S).card : ℝ) / S.card ≤
          (2 : ℝ) ^ (1 - (⌊Real.sqrt n / 3⌋₊ : ℝ))
@[expose] def cosets : Prop :=
  ∀ (F B : Type) [Fintype F] [Fintype B] [AddCommGroup F] [AddCommGroup B] (e : F → B → ℂ),
    perfect e →
    (∀ (S : Set F) (T : Set B) (x : F) (y : B), x ∈ S → y ∈ T →
      (∀ z ∈ S, ∀ w ∈ T, e z w = e x y) →
      ∃ (H : AddSubgroup F) (K : AddSubgroup B),
        (∀ z ∈ S, z - x ∈ H) ∧ (∀ w ∈ T, w - y ∈ K) ∧
        ∀ z w, z - x ∈ H → w - y ∈ K → e z w = e x y) ∧
    ∀ (H : AddSubgroup F) (K : AddSubgroup B) (x : F) (y : B),
      (∀ z w, z - x ∈ H → w - y ∈ K → e z w = e x y) → ∀ u ∈ H, ∀ v ∈ K, e u v = 1

end ApproximateDuality.Rank

namespace ApproximateDuality.Return
@[expose] def walsh : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (u : Law (Fin n → ZMod 2)), (∀ x, u.mass x = ((2 : ℝ) ^ n)⁻¹) →
    ∀ M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℤ,
    (∀ x y, (M x y : ZMod 2) = dot x y) →
    (∃ s t : (Fin n → ZMod 2) → ℤ,
      ρ ≤ ∑ x, ∑ y, if M x y = s x + t y then u.mass x * u.mass y else 0) →
    c * (n : ℝ) ^ 2 ≤ ((M.map (fun a => (a : ℚ))).rank : ℝ)
@[expose] def low : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommGroup G] (t : ℕ) (p : Fin t → Law G),
    let μ : Fin t → G → ℝ := fun j z => ∑ x, (p j).mass x * (p j).mass (x - z)
    let ρ : ℝ := ∑ w : Fin t → G, if ∑ j, w j = 0 then ∏ j, μ j (w j) else 0
    let d : ℝ := -bits ρ
    ∀ ν : Law (Fin t → G),
    (∀ z, ν.mass z = (if ∑ j, z j = 0 then ∏ j, μ j (z j) else 0) / ρ) →
    (∀ A : Finset (Fin t),
      let P : G → ℝ := fun x =>
        ∑ w : Fin t → G, if ∑ j ∈ A, w j = x then ∏ j, μ j (w j) else 0
      let Q : G → ℝ := fun x =>
        ∑ w : Fin t → G, if ∑ j ∈ Aᶜ, w j = x then ∏ j, μ j (w j) else 0
      let R : G → ℝ := fun x => ∑ z, if ∑ j ∈ A, z j = x then ν.mass z else 0
      (∀ x, P (-x) = P x) ∧ (∀ x, Q (-x) = Q x) ∧
      (∀ x, R x = (2 : ℝ) ^ d * P x * Q x) ∧
      -∑ x, R x * bits (R x) =
        d - ∑ x, R x * (bits (R x) - bits (P x)) - ∑ x, R x * (bits (R x) - bits (Q x)) ∧
      -∑ x, R x * bits (R x) ≤ d) ∧
    ∀ q : ℕ, 1 ≤ q →
      (∀ c : Fin t → Fin q,
        recordEntropy ν (fun z w => ∑ j, (c j).val • z j = ∑ j, (c j).val • w j) ≤
          ((q : ℝ) - 1) * d) ∧
      (∑ c : Fin t → Fin q,
        recordEntropy ν (fun z w => ∑ j, (c j).val • z j = ∑ j, (c j).val • w j)) /
          ((q : ℝ) ^ t) ≤ ((q : ℝ) - 1) * d
@[expose] def recordCost : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommGroup G] (t : ℕ) (μ : Fin t → Law G),
    let orig : (Fin t → G) → ℝ := fun w => ∏ j, (μ j).mass (w j)
    let ρ : ℝ := ∑ w : Fin t → G, if ∑ j, w j = 0 then orig w else 0
    ∀ ν : Law (Fin t → G), (∀ z, ν.mass z = (if ∑ j, z j = 0 then orig z else 0) / ρ) →
    ∀ (α : Type) (L : (Fin t → G) → α),
      let m : α → ℝ := fun l => ∑ w, if L w = l then ν.mass w else 0
      let D : α → ℝ := fun l => ∑ w, (if L w = l then ν.mass w else 0) / m l *
        (bits ((if L w = l then ν.mass w else 0) / m l) - bits (orig w))
      (∀ l, 0 < m l → D l = -bits (ρ * m l)) ∧
      (∑ z, ν.mass z * D (L z) = -bits ρ + recordEntropy ν (fun z w => L z = L w)) ∧
      ∀ l, 0 < m l → ∀ (B : AddSubgroup G) (S : Finset (Fin t)) (x : Fin t → G),
        (∀ w, L w = l → 0 < ν.mass w → ∀ j ∈ S, w j - x j ∈ B) →
        -bits (∏ j ∈ S, cosetMass (μ j) B (x j)) ≤ D l
@[expose] def rect : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q t : ℕ, 2 ≤ q → 1 ≤ t →
    ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
    ∀ (p : Fin t → Law F) (η : ℝ), 0 < η → η ≤ 1 →
    let μ : Fin t → F → ℝ := fun j z => ∑ x, (p j).mass x * (p j).mass (x - z)
    let ρ : ℝ := ∑ w : Fin t → F, if ∑ j, w j = 0 then ∏ j, μ j (w j) else 0
    let d : ℝ := -bits ρ
    ∀ ν : Law (Fin t → F),
    (∀ z, ν.mass z = (if ∑ j, z j = 0 then ∏ j, μ j (z j) else 0) / ρ) →
    ∃ B : (Fin t → F) → AddSubgroup F,
      let HL : ℝ := recordEntropy ν (fun x y => B x = B y ∧ ∀ j, x j - y j ∈ B x)
      (∑ z, ν.mass z * ∑ j, collision (p j) (B z) ≤ d + HL) ∧
      (∑ z, ν.mass z * logSize (B z) ≤ (1 + η) * (((q : ℝ) - 1) * d)) ∧
      HL ≤ C * (q : ℝ) ^ 3 * (((q : ℝ) - 1) * d) / η

end ApproximateDuality.Return

namespace ApproximateDuality.Spectral
@[expose] def lemNine : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, 2 ≤ q → ∀ (F : Type) [Fintype F] [AddCommGroup F],
    (∀ x : F, q • x = 0) → ∀ k : ℕ, 1 ≤ k → ∀ (p : Fin k → Law F) (s M : ℝ), 1 ≤ s →
    IsLeast (Set.range fun B : AddSubgroup F => logSize B + s * ∑ i, collision (p i) B) M →
    ∀ t : ℕ, (q : ℝ) ^ C * s ≤ t →
      9 / 10 * M ≤ -bits (∑ z, repeatedMass p t z ^ 2)
@[expose] def lemRel : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, 2 ≤ q → ∀ (F : Type) [Fintype F] [AddCommGroup F],
    (∀ x : F, q • x = 0) → ∀ (Y : Law F) (β : ℝ), 0 < β → β ≤ 1 →
    let r := bits (Fintype.card F)
    (∀ B : AddSubgroup F, β * (r - logSize B) ≤ collision Y B) →
    ∀ t : ℕ, (q : ℝ) ^ C / β ≤ t →
      r - -bits (∑ z, sumMass (fun _ : Fin t => Y) z ^ 2) ≤ (r - -bits (∑ z, Y.mass z ^ 2)) / 4
@[expose] def tilt : Prop :=
  ∀ (G D : Type) [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D] (e : G → D → ℂ),
    perfect e → ∀ P : Law G,
    let r := bits (Fintype.card G)
    let φ (y : D) : ℝ := ‖∑ x, (P.mass x : ℂ) * e x y‖
    (∀ B : AddSubgroup G, 9 / 10 * (r - logSize B) ≤ collision P B) →
    (∀ (V : AddSubgroup D) (y₀ : D),
      (∑ y, if y - y₀ ∈ V then φ y ^ 2 else 0) ≤ (2 : ℝ) ^ (logSize V / 10)) ∧
    ∀ R : ℕ, 1 ≤ R →
      let deficit := r - -bits (∑ x, P.mass x ^ 2)
      deficit / 4 ≤ bits (∑ y, φ y ^ (2 * R)) →
      ∀ T : Law D, (∀ y, T.mass y = φ y ^ (2 * R) / ∑ w, φ w ^ (2 * R)) →
      ∀ V : AddSubgroup D, 2 * deficit ≤ logSize V + 8 * collision T V
@[expose] def lemSpec : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, 2 ≤ q →
    ∀ (G D : Type) [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D],
    (∀ x : G, q • x = 0) → ∀ e : G → D → ℂ, perfect e →
    ∀ k : ℕ, 1 ≤ k → ∀ (p : Fin k → Law G) (s M : ℝ), 1 ≤ s →
    IsLeast (Set.range fun B : AddSubgroup G => logSize B + s * ∑ i, collision (p i) B) M →
    ∀ f : G → ℂ, (∀ x, ‖f x‖ ≤ 1) → ∀ u : ℝ, 0 < u →
      let coeff (y : D) : ℂ := ∑ x, (sumMass p x : ℂ) * f x * e x y
      let K := (q : ℝ) ^ C * s * u
      ((Finset.univ.filter fun y => (2 : ℝ) ^ (-u) ≤ ‖coeff y‖).card : ℝ) ≤
        (2 : ℝ) ^ (bits (Fintype.card G) - M + C * K * bits (2 + M / K))
@[expose] def fourierSum : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, 2 ≤ q →
    ∀ (G D : Type) [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D],
    (∀ x : G, q • x = 0) → ∀ e : G → D → ℂ, perfect e →
    ∀ k : ℕ, 1 ≤ k → ∀ (p : Fin k → Law G) (s M : ℝ), 1 ≤ s →
    IsLeast (Set.range fun B : AddSubgroup G => logSize B + s * ∑ i, collision (p i) B) M →
    ∀ t : ℕ,
      let T := (t : ℝ) / ((q : ℝ) ^ C * s)
      8 * C ≤ T →
      ∑ y, ‖∑ x, (sumMass p x : ℂ) * e x y‖ ^ t ≤
        (2 : ℝ) ^ (bits (Fintype.card G) - M + 8 * C * M * (2 : ℝ) ^ (-(T / (2 * C))))

end ApproximateDuality.Spectral

namespace ApproximateDuality.Tuple
section
variable {Ω β G : Type} [Fintype Ω] [AddCommGroup G] {t : ℕ}
@[expose] def prob (p : Law Ω) (L : Ω → β) (ℓ : β) : ℝ :=
  ∑ y, if ℓ = L y then p.mass y else 0
@[expose] def ent (p : Law Ω) (L : Ω → β) : ℝ :=
  recordEntropy p (fun x y => L x = L y)
@[expose] def form {q t : ℕ} (z : Fin t → Fin q) (y : Fin t → G) : G := ∑ i, (z i).val • y i
@[expose] def hpar (q : ℕ) (p : Law Ω) (Y : Ω → Fin t → G) : ℝ :=
  (∑ z : Fin t → Fin q, ent p (fun x => form z (Y x))) / (q : ℝ) ^ t
@[expose] def linearLabel (q : ℕ) (Y : Ω → Fin t → G) (L : Ω → β) : Prop :=
  ∃ v z : Fin t → Fin q, ∀ x y, L x = L y ↔
    form v (Y x) = form v (Y y) ∧ form z (Y x) = form z (Y y)
inductive History (q : ℕ) {t : ℕ} {Ω : Type} [Fintype Ω] :
    {G : Type} → [AddCommGroup G] → Law Ω → (Ω → Fin t → G) →
    (Ω → AddSubgroup G) → (Ω → Ω → Prop) → (ℕ → ℝ) → Prop where
  | leaf {G : Type} [AddCommGroup G] (p : Law Ω) (Y : Ω → Fin t → G)
      (hz : hpar q p Y = 0) :
      History q p Y (fun _ => ⊥) (fun _ _ => True) (fun _ => 0)
  | branch {G β : Type} [AddCommGroup G] (p : Law Ω) (Y : Ω → Fin t → G)
      (L : Ω → β) (S : β → AddSubgroup G) (Q : β → Law Ω)
      (B : (l : β) → Ω → AddSubgroup (G ⧸ S l)) (r : β → Ω → Ω → Prop)
      (u : β → ℕ → ℝ) (hl : linearLabel q Y L)
      (hc : ∀ l, 0 < prob p L l → ∀ x, (Q l).mass x =
        if l = L x then p.mass x / prob p L l else 0)
      (ht : ∀ l, (∃ x, p.mass x ≠ 0 ∧ L x = l) →
        History q (Q l) (fun y i => (Y y i : G ⧸ S l)) (B l) (r l) (u l)) :
      History q p Y (fun x => (B (L x) x).comap (QuotientAddGroup.mk' (S (L x))))
        (fun x y => (L x, r (L x) x) = (L y, r (L y) y))
        (fun i => Nat.casesOn i (hpar q p Y) (fun j => ∑ x, p.mass x * u (L x) j))
end
@[expose] def bsgClaim : Prop :=
  ∀ (Ω G : Type) [Fintype Ω] [Fintype G] [AddCommGroup G] (p : Law Ω) (U V : Ω → G)
    (P : G → Law G),
    (∀ s g, 0 < (∑ x, if U x - V x = s then p.mass x else 0) →
      (P s).mass g = (∑ x, if U x = g ∧ U x - V x = s then p.mass x else 0) /
        ∑ x, if U x - V x = s then p.mass x else 0) →
    let HU := recordEntropy p (fun x y => U x = U y)
    let HV := recordEntropy p (fun x y => V x = V y)
    let HUV := recordEntropy p (fun x y => (U x, V x) = (U y, V y))
    let HS := recordEntropy p (fun x y => U x - V x = U y - V y)
    ∑ x, p.mass x * (differenceEntropy (P (U x - V x)) - quotientEntropy (P (U x - V x)) ⊥) ≤
      6 * (HU + HV - HUV) + 4 * HS - 2 * HU - 2 * HV
@[expose] def moveClaim : Prop :=
  ∀ (Ω G : Type) [Fintype Ω] [AddCommGroup G] (p : Law Ω) (U V : Ω → G) (B : AddSubgroup G),
    let HU := recordEntropy p (fun x y => U x = U y)
    let HV := recordEntropy p (fun x y => V x = V y)
    let HUV := recordEntropy p (fun x y => (U x, V x) = (U y, V y))
    recordEntropy p (fun x y => V x - V y ∈ B) ≤
      recordEntropy p (fun x y => U x + V x = U y + V y) - HU +
        recordEntropy p (fun x y => U x - U y ∈ B) + (HU + HV - HUV)
@[expose] def revealClaim : Prop :=
  ∀ q t : ℕ, 2 ≤ q → ∀ (G : Type) [Fintype G] [AddCommGroup G],
    (∀ x : G, q • x = 0) → ∀ p : Law (Fin t → G),
    let T (z : Fin t → Fin q) (x : Fin t → G) : G := ∑ i, (z i).val • x i
    let N : ℝ := (q : ℝ) ^ t
    let h := (∑ z, recordEntropy p (fun x y => T z x = T z y)) / N
    let j := (∑ z, ∑ w, (recordEntropy p (fun x y => T z x = T z y) +
      recordEntropy p (fun x y => T w x = T w y) -
      recordEntropy p (fun x y => (T z x, T w x) = (T z y, T w y)))) / N ^ 2
    let j' := (∑ v, ∑ z, ∑ w, (recordEntropy p (fun x y => (T v x, T z x) = (T v y, T z y)) +
      recordEntropy p (fun x y => (T v x, T w x) = (T v y, T w y)) -
      recordEntropy p (fun x y => (T v x, T z x, T w x) = (T v y, T z y, T w y)) -
      recordEntropy p (fun x y => T v x = T v y))) / N ^ 3
    ∀ P : (Fin t → Fin q) → (Fin t → Fin q) → G × G → Law (Fin t → G),
      (∀ v z ℓ x, 0 < (∑ y, if (T v y, T z y) = ℓ then p.mass y else 0) →
        (P v z ℓ).mass x = (if (T v x, T z x) = ℓ then p.mass x else 0) /
          ∑ y, if (T v y, T z y) = ℓ then p.mass y else 0) →
      let h' (v z : Fin t → Fin q) := ∑ x, p.mass x *
        ((∑ w, recordEntropy (P v z (T v x, T z x)) (fun a b => T w a = T w b)) / N)
      (∑ v, ∑ z, recordEntropy p (fun x y => (T v x, T z x) = (T v y, T z y))) / N ^ 2 ≤
          2 * h ∧
        (∑ v, ∑ z, h' v z) / N ^ 2 = h - j - j' ∧
        ∀ δ : ℝ, δ * h ≤ j ∨ δ * h ≤ j' → (∑ v, ∑ z, h' v z) / N ^ 2 ≤ (1 - δ) * h
@[expose] def commonClaim : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q t : ℕ, 2 ≤ q → ∀ (G : Type) [Fintype G] [AddCommGroup G],
    (∀ x : G, q • x = 0) → ∀ p : Law (Fin t → G),
    let T (z : Fin t → Fin q) (x : Fin t → G) : G := ∑ i, (z i).val • x i
    let N : ℝ := (q : ℝ) ^ t
    let h := (∑ z, recordEntropy p (fun x y => T z x = T z y)) / N
    let j := (∑ z, ∑ w, (recordEntropy p (fun x y => T z x = T z y) +
      recordEntropy p (fun x y => T w x = T w y) -
      recordEntropy p (fun x y => (T z x, T w x) = (T z y, T w y)))) / N ^ 2
    let j' := (∑ v, ∑ z, ∑ w, (recordEntropy p (fun x y => (T v x, T z x) = (T v y, T z y)) +
      recordEntropy p (fun x y => (T v x, T w x) = (T v y, T w y)) -
      recordEntropy p (fun x y => (T v x, T z x, T w x) = (T v y, T z y, T w y)) -
      recordEntropy p (fun x y => T v x = T v y))) / N ^ 3
    let PT (v : Fin t → Fin q) (s : G) : ℝ := ∑ y, if T v y = s then p.mass y else 0
    let A := C * (q : ℝ) ^ 3
    ∀ (P : (Fin t → Fin q) → (Fin t → Fin q) → G → Law G)
      (Q : (Fin t → Fin q) → G → Law (Fin t → G)),
      (∀ v z s g, 0 < PT v s →
        (P v z s).mass g = (∑ y, if T z y = g ∧ T v y = s then p.mass y else 0) / PT v s) →
      (∀ v s x, 0 < PT v s → (Q v s).mass x = (if T v x = s then p.mass x else 0) / PT v s) →
      ∃ B : (Fin t → Fin q) → (Fin t → Fin q) → G → AddSubgroup G,
      (∀ v z s, 0 < PT v s →
        quotientEntropy (P v z s) (B v z s) ≤
          A * (differenceEntropy (P v z s) - quotientEntropy (P v z s) ⊥) ∧
        logSize (B v z s) ≤ quotientEntropy (P v z s) ⊥ +
          A * (differenceEntropy (P v z s) - quotientEntropy (P v z s) ⊥)) ∧
      let h' (v z : Fin t → Fin q) := ∑ x, p.mass x *
        ((∑ w, recordEntropy (Q v (T v x)) (fun a b => T w a - T w b ∈ B v z (T v x))) / N)
      (∑ v, ∑ z, ∑ x, p.mass x * (differenceEntropy (P v z (T v x)) -
          quotientEntropy (P v z (T v x)) ⊥)) / N ^ 2 ≤ 6 * j ∧
        (∑ v, ∑ z, ∑ x, p.mass x * quotientEntropy (P v z (T v x)) (B v z (T v x))) / N ^ 2 ≤
          6 * A * j ∧
        (∑ v, ∑ z, ∑ x, p.mass x * logSize (B v z (T v x))) / N ^ 2 ≤ h + 6 * A * j ∧
        (∑ v, ∑ z, h' v z) / N ^ 2 ≤ 6 * A * j + j' ∧
        ∀ δ : ℝ, j ≤ δ * h → j' ≤ δ * h → (∑ v, ∑ z, h' v z) / N ^ 2 ≤ 7 * A * δ * h
@[expose] def fixClaim : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    (∀ q : ℕ, 2 ≤ q → ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
      ∀ P : Law F, ∃ H : AddSubgroup F,
        quotientEntropy P H ≤ C * (q : ℝ) ^ 3 * (differenceEntropy P - quotientEntropy P ⊥) ∧
        logSize H ≤ quotientEntropy P ⊥ +
          C * (q : ℝ) ^ 3 * (differenceEntropy P - quotientEntropy P ⊥)) ∧
    ∀ q t : ℕ, 2 ≤ q → ∀ (G : Type) [Fintype G] [AddCommGroup G],
      (∀ x : G, q • x = 0) → ∀ (p : Law (Fin t → G)) (η : ℝ), 0 < η → η ≤ 1 →
      let T (z : Fin t → Fin q) (x : Fin t → G) : G := ∑ i, (z i).val • x i
      let N : ℝ := (q : ℝ) ^ t
      let h := (∑ z, recordEntropy p (fun x y => T z x = T z y)) / N
      let δ := η / (100 * (C * (q : ℝ) ^ 3))
      (∀ v, recordEntropy p (fun x y => T v x = T v y) ≤ 2 * h) ∧
      (∀ v z, recordEntropy p (fun x y => (T v x, T z x) = (T v y, T z y)) ≤ 4 * h) ∧
      ∃ (β : Type) (L : (Fin t → G) → β) (B : β → AddSubgroup G),
        linearLabel q id L ∧ recordEntropy p (fun x y => L x = L y) ≤ 4 * h ∧
        ∀ Q : β → Law (Fin t → G),
          (∀ ℓ x, 0 < (∑ y, if L y = ℓ then p.mass y else 0) →
            (Q ℓ).mass x = (if L x = ℓ then p.mass x else 0) /
              ∑ y, if L y = ℓ then p.mass y else 0) →
          let h' := ∑ x, p.mass x *
            ((∑ w, recordEntropy (Q (L x)) (fun a b => T w a - T w b ∈ B (L x))) / N)
          (∑ x, p.mass x * logSize (B (L x))) + (1 + η) * h' ≤ (1 + η) * h ∧
            h' ≤ (1 - δ) * h
@[expose] def iterationClaim : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    (∀ q : ℕ, 2 ≤ q → ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
      ∀ P : Law F, ∃ H : AddSubgroup F,
        quotientEntropy P H ≤ C * (q : ℝ) ^ 3 * (differenceEntropy P - quotientEntropy P ⊥) ∧
        logSize H ≤ quotientEntropy P ⊥ +
          C * (q : ℝ) ^ 3 * (differenceEntropy P - quotientEntropy P ⊥)) ∧
    ∀ q t : ℕ, 2 ≤ q → ∀ (G : Type) [Fintype G] [AddCommGroup G],
      (∀ x : G, q • x = 0) → ∀ (p : Law (Fin t → G)) (η : ℝ), 0 < η → η ≤ 1 →
      let T (z : Fin t → Fin q) (x : Fin t → G) : G := ∑ i, (z i).val • x i
      let h := (∑ z, recordEntropy p (fun x y => T z x = T z y)) / (q : ℝ) ^ t
      let δ := η / (100 * (C * (q : ℝ) ^ 3))
      ∃ B : (Fin t → G) → AddSubgroup G,
        (∑ x, p.mass x * logSize (B x)) ≤ (1 + η) * h ∧
        ∃ path : (Fin t → G) → (Fin t → G) → Prop,
          (∀ x y, p.mass x ≠ 0 → p.mass y ≠ 0 → path x = path y →
            B x = B y ∧ ∀ i, x i - y i ∈ B x) ∧
          (∃ u, History q p id B path u ∧ ∀ i, u i ≤ (1 - δ) ^ i * h) ∧
          recordEntropy p (fun x y => path x = path y) ≤ 4 * h / δ ∧
          recordEntropy p (fun x y => B x = B y ∧ ∀ i, x i - y i ∈ B x) ≤ 4 * h / δ
@[expose] def signsClaim : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommGroup G] (p : Law G) (t : ℕ) (neg : Fin t → Bool),
    -bits (∑ z, (∑ x : Fin t → G, if (∑ i, if neg i then -x i else x i) = z then
      ∏ i, p.mass (x i) else 0) ^ 2) = -bits (∑ z, sumMass (fun _ : Fin t => p) z ^ 2)
@[expose] def signedClaim : Prop :=
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ q : ℕ, 2 ≤ q →
    ∀ (G : Type) [Fintype G] [AddCommGroup G], (∀ x : G, q • x = 0) →
    ∀ (p : Law G) (α : ℝ), 0 < α →
    (∀ (B : AddSubgroup G) (x : G), cosetMass p B x ≤ (B.index : ℝ) ^ (-α)) →
    ∀ t : ℕ, (q : ℝ) ^ C₀ / α ≤ t → ∀ neg : Fin t → Bool,
      9 / 10 * bits (Fintype.card G) ≤
        -bits (∑ z, (∑ x : Fin t → G, if (∑ i, if neg i then -x i else x i) = z then
          ∏ i, p.mass (x i) else 0) ^ 2)

end ApproximateDuality.Tuple
/-- Theorem 1.1. For independent binary vectors in dimension n ≥ 1 with absolute bias at least 2^(−h), 0 ≤ h ≤ n, the dot product is constant on affine subspaces retaining at least 2^(−C√(nh)) mass each. -/
theorem ApproximateDuality.binary_holds :
    ApproximateDuality.binary := by sorry
/-- Theorem 1.2. For independent inputs to a perfect pairing with q ≥ 2, qG = 0 and n = log₂|G|, weighted bias at least 2^(−h) for 0 ≤ h ≤ n gives constant cosets with loss at most q^C√(nh) bits per side. The two weights have modulus at most one and must both be identically one when h is below one. -/
theorem ApproximateDuality.duality_holds :
    ApproximateDuality.duality := by sorry
/-- Theorem 1.3. If dot products modulo m ≥ 2 vanish exactly on the diagonal, the family in dimension d ≥ 1 has at most 2^(m^C√d) pairs. -/
theorem ApproximateDuality.matching_holds :
    ApproximateDuality.matching := by sorry
/-- Theorem 1.4. For qG = 0 and q ≥ 2 the collision entropy d of a sum of independent inputs is at most the log size of any subgroup plus the sum of the quotient collision entropies. Some subgroup makes that cost at most Cq⁴d. -/
theorem ApproximateDuality.mixing_holds :
    ApproximateDuality.mixing := by sorry
/-- Theorem 1.4. For qG = 0, q ≥ 2 and positive D and k, if each quotient by a subgroup of log size at most D retains k bits of collision entropy, the sum of t independent copies has at least min(D,tk)/(Cq⁴) bits. -/
theorem ApproximateDuality.growth_holds :
    ApproximateDuality.growth := by sorry
/-- Theorem 1.5. For qG = 0, q ≥ 2, s ≥ 1 and t ≥ 1 independent repetitions of a nonempty list of independent inputs, min-entropy is at least (1−C2^(−t/(q^C s)))M_s and at most the collision entropy, which is at most M_t. Here M_s minimizes log subgroup size plus s times the summed quotient collision entropies. -/
theorem ApproximateDuality.repetition_holds :
    ApproximateDuality.repetition := by sorry
/-- Theorem 2.1. For qG = 0 and q ≥ 2, average the entropies of fixed forms of a possibly dependent tuple over all coefficient vectors modulo q to obtain h. For 0 < η ≤ 1, a subgroup determined by the tuple has expected log size at most (1+η)h and joint entropy with all coordinate cosets at most Cq³h/η. -/
theorem ApproximateDuality.compression_holds :
    ApproximateDuality.compression := by sorry
/-- Theorem 7.1. Suppose an integer matrix sampled at independent indices has absolute parity correlation at most 2^(−u), u > 0, against every pair of complex row and column weights of modulus at most one. Agreement with integer row plus column offsets on product mass at least ρ > 0 then forces rational rank at least c(ρ)u². -/
theorem ApproximateDuality.integerLift_holds :
    ApproximateDuality.integerLift := by sorry
/-- Section 1. For two nonempty sets of binary vectors in dimension n ≥ 1, suppose the independent uniform inputs have absolute bias at least 2^(−h) with h ≥ 0. There exist affine subspaces on whose product the dot product is constant, each retaining a fraction at least 2^(−C√(nh)) of the corresponding set. -/
theorem ApproximateDuality.Families.sets_verified :
    ApproximateDuality.Families.sets := by sorry
/-- Section 1. Most likely points cost at most n bits each, enough when h ≥ n. At absolute bias one the dot product is constant on the two supports and a rectangle retains all mass. -/
theorem ApproximateDuality.Families.points_verified :
    ApproximateDuality.Families.points := by sorry
/-- Section 1. The empty family satisfies the bound. For nonempty families with m ≥ 2, log size is O_m(√d) at fixed modulus. For every ε > 0 some δ > 0 gives log size at most d^(1/2+ε) whenever d ≥ 1 and m ≤ d^δ. -/
theorem ApproximateDuality.Families.fixed_verified :
    ApproximateDuality.Families.fixed := by sorry
/-- Section 1. The left vectors of a matching family are distinct, so a nonempty family has log size at most d log₂ m. -/
theorem ApproximateDuality.Families.trivialMatching_verified :
    ApproximateDuality.Families.trivialMatching := by sorry
/-- Section 1. The bound m^C√d improves on d log₂ m when d exceeds m^(2C)/(log₂ m)². -/
theorem ApproximateDuality.Families.matchingCrossover_verified :
    ApproximateDuality.Families.matchingCrossover := by sorry
/-- Theorem 1.4. For any subgroup, its log size plus the summed collision entropies modulo it bounds the collision entropy of the independent sum from above. -/
theorem ApproximateDuality.Growth.mixLower_verified :
    ApproximateDuality.Growth.mixLower := by sorry
/-- Theorem 1.5. In a repeated sum the largest point mass is at least the collision probability, so min-entropy is at most collision entropy. -/
theorem ApproximateDuality.Growth.rateOrder_verified :
    ApproximateDuality.Growth.rateOrder := by sorry
/-- Theorem 1.5. For t repetitions the collision entropy is at most the log size of any subgroup plus t times the summed quotient collision entropies of one list. -/
theorem ApproximateDuality.Growth.rateUpper_verified :
    ApproximateDuality.Growth.rateUpper := by sorry
/-- Section 1. For qG = 0, q ≥ 2, s ≥ 1 and ε strictly between zero and one, at least q^C s log₂(2/ε) repetitions suffice to reach min-entropy (1−ε)M_s. -/
theorem ApproximateDuality.Growth.accuracy_verified :
    ApproximateDuality.Growth.accuracy := by sorry
/-- Section 1. For a bit of mean 1/(2s) with s ≥ 2, M_s equals one. Reaching min-entropy 1−ε requires at least (s/2) log₂(1/ε) repetitions. -/
theorem ApproximateDuality.Growth.oneBit_verified :
    ApproximateDuality.Growth.oneBit := by sorry
/-- Section 8. Taking N independent copies of each input as a product law multiplies the minimum cost M_s by exactly N, even when minimizing over all subgroups. -/
theorem ApproximateDuality.Growth.products_verified :
    ApproximateDuality.Growth.products := by sorry
/-- Section 1. A row weight cancels the phase of a fair bit paired with a fixed nontrivial character. Weighted bias is one, yet a constant rectangle of positive mass loses at least one bit on the first side. -/
theorem ApproximateDuality.Noise.weights_verified :
    ApproximateDuality.Noise.weights := by sorry
/-- Section 1. For the dot product modulo m ≥ 2 in dimension d, the character estimate applies with q = m and n = d log₂ m, including the same restriction on the two weights for h below one. -/
theorem ApproximateDuality.Noise.modulus_verified :
    ApproximateDuality.Noise.modulus := by sorry
/-- Section 1. When q^(2C)h is below n, the character estimate improves on the worst-case n-bit loss from taking most likely points. Uniform inputs attain that point cost. -/
theorem ApproximateDuality.Noise.crossover_verified :
    ApproximateDuality.Noise.crossover := by sorry
/-- Section 4. For independent A, B and C, adding C raises the entropy of A+B by at most the gain for A alone. The same inequality holds conditionally under conditional independence. -/
theorem ApproximateDuality.Noise.independentAddition_verified :
    ApproximateDuality.Noise.independentAddition := by sorry
/-- Section 4. For independent copies A and B of Y, the entropy of A−2B is at most H(Y)+3Δ(Y), where Δ(Y) is the entropy gain from subtracting an independent copy. -/
theorem ApproximateDuality.Noise.dilate_verified :
    ApproximateDuality.Noise.dilate := by sorry
/-- Section 4. Form 4a independent lists of differences Xᵢ−Xᵢ′ from independent copies, and condition on total zero. Given the sum S of the first 2a lists, those lists are independent of the two remaining block sums jointly. For the first remaining block sum Y, the difference growth of the law of Y given S = s averages at most 18(d₄ₐ−dₐ) over s. Here dᵣ is the collision entropy of the sum of r original lists before differencing. -/
theorem ApproximateDuality.Noise.blocks_verified :
    ApproximateDuality.Noise.blocks := by sorry
/-- Section 4. Four differences of independent bits of mean 1/4 show that the last two sums can be dependent after conditioning on a zero total. -/
theorem ApproximateDuality.Noise.dependent_verified :
    ApproximateDuality.Noise.dependent := by sorry
/-- Section 4. Form 4a independent lists of differences Xᵢ−Xᵢ′ from independent copies, and condition on total zero. For their first 2a lists let S be the sum and T a fixed form with coefficients from 0 to q−1. The conditional entropy H(T given S), averaged over S, is at most d₄ₐ+57⌈log₂ q⌉(d₄ₐ−dₐ), where dᵣ is the collision entropy of the sum of r original lists before differencing. -/
theorem ApproximateDuality.Noise.digits_verified :
    ApproximateDuality.Noise.digits := by sorry
/-- Section 3. For 0 < α ≤ 1, the bound index^(−α) on every coset mass passes to surjective homomorphic images because pulling back a coset preserves its mass and index. -/
theorem ApproximateDuality.Pairing.slopeImage_verified :
    ApproximateDuality.Pairing.slopeImage := by sorry
/-- Section 3. For 0 < α ≤ 1, the coset mass bound of index^(−α) forces each projected collision entropy to be at least α times the log order of the quotient. -/
theorem ApproximateDuality.Pairing.slopeEntropy_verified :
    ApproximateDuality.Pairing.slopeEntropy := by sorry
/-- Section 3. In a binary vector space with coset masses at most index^(−α), 0 < α ≤ 1, a constant times 1/α independent draws suffice for the sum to reach three quarters of the log group order in collision entropy. -/
theorem ApproximateDuality.Pairing.binaryShortcut_verified :
    ApproximateDuality.Pairing.binaryShortcut := by sorry
/-- Section 5. Assume independent inputs to a perfect pairing, qG = 0, q ≥ 2, n = log₂|G| and weights of modulus at most one. On side i require every coset mass to be at most index^(−αᵢ), 0 < αᵢ ≤ 1, and take an even length tᵢ ≥ q^C₀/αᵢ. The mean pairing of balanced signed sums is real and lies between the absolute weighted bias raised to t₁t₂ and 2^(−n/4). -/
theorem ApproximateDuality.Pairing.jensen_verified :
    ApproximateDuality.Pairing.jensen := by sorry
/-- Section 5. For independent inputs to a perfect pairing, weights of modulus at most one and positive even lengths a and b, the absolute weighted bias raised to the power ab is at most 2^((n−H₂(aX)−H₂(bY))/2), where aX and bY denote sums of independent copies. -/
theorem ApproximateDuality.Pairing.moments_verified :
    ApproximateDuality.Pairing.moments := by sorry
/-- Section 5. For q ≥ 2, C₀ ≥ 0 and 1 ≤ h ≤ n, set α = q^(C₀+4)√(h/n). If α is below one, the least even integer t ≥ q^C₀/α satisfies t ≤ √(n/h)/4 and 4(h+1)t² ≤ n/2. -/
theorem ApproximateDuality.Pairing.lengthad_verified :
    ApproximateDuality.Pairing.lengthad := by sorry
/-- Section 5. For independent inputs to a perfect pairing with qG = 0, q ≥ 2 and n = log₂|G|, weights of modulus at most one and absolute weighted bias at least 2^(−h) with h ≥ 1 give cosets on whose product the pairing is constant, losing at most q^C√(nh) bits each. If h ≤ n and α = q^(C₀+4)√(h/n) is below one, one can select laws on translated subgroups dominated by 2^(h+3+αn) times the original laws. Quotienting these subgroups by their mutual annihilators gives a perfect pairing of at most half the log order with new weights of modulus at most one and absolute weighted bias at least 2^(−h−1). -/
theorem ApproximateDuality.Pairing.descent_verified :
    ApproximateDuality.Pairing.descent := by sorry
/-- Section 5. For independent inputs to a perfect pairing with qG = 0 and q ≥ 2, unweighted bias at least 2^(−h) with h in [0,1) and h ≤ n gives constant cosets losing at most q^C√(nh) bits per side. At h = 0 the pairing is constant on the supports. -/
theorem ApproximateDuality.Pairing.nearUnit_verified :
    ApproximateDuality.Pairing.nearUnit := by sorry
/-- Section 5. For independent inputs to a perfect pairing with qG = 0 and q ≥ 2, weights of modulus at most one and absolute weighted bias at least 2^(−h), loss L = q^C√(nh) suffices when h ≥ 1. For h strictly between zero and one the weaker loss 2L+log₂ q still holds. -/
theorem ApproximateDuality.Pairing.weightedSmall_verified :
    ApproximateDuality.Pairing.weightedSmall := by sorry
/-- Section 5. A nonempty constant rectangle for a perfect pairing extends to a product of cosets with the same value and orthogonal direction subgroups. -/
theorem ApproximateDuality.Rank.cosets_verified :
    ApproximateDuality.Rank.cosets := by sorry
/-- Section 5. For n ≥ 1 and 0 ≤ h ≤ n, independent Bernoulli coordinates of mean √(h/n)/4 on both sides give bias at least 2^(−h) and force at least one side of every constant rectangle to lose at least c√(nh) bits. -/
theorem ApproximateDuality.Rank.sharp_verified :
    ApproximateDuality.Rank.sharp := by sorry
/-- Section 5. For large n, the uniform binary layer of weight k = ⌊√n/3⌋ has bias at least 7/9, yet each constant rectangle retains at most a 2^(1−k) fraction on some side. -/
theorem ApproximateDuality.Rank.layer_verified :
    ApproximateDuality.Rank.layer := by sorry
/-- Section 7. Among all integer matrices reducing modulo two to the binary inner product in dimension n, the least rational rank is n. -/
theorem ApproximateDuality.Rank.parityRank_verified :
    ApproximateDuality.Rank.parityRank := by sorry
/-- Section 3. For independent Xⱼ and independent copies Xⱼ′, condition the differences Dⱼ = Xⱼ−Xⱼ′ on a zero total of probability 2^(−d). Every subset sum of the Dⱼ then has entropy at most d and each fixed form in them with coefficients from 0 to q−1 has entropy at most (q−1)d. -/
theorem ApproximateDuality.Return.low_verified :
    ApproximateDuality.Return.low := by sorry
/-- Section 3. Condition independent variables on a zero sum of probability 2^(−d). Recording a deterministic label L raises the mean divergence from the original product law to d+H(L). For each label of positive probability the divergence bounds the cost of its forced coset constraints. -/
theorem ApproximateDuality.Return.recordCost_verified :
    ApproximateDuality.Return.recordCost := by sorry
/-- Section 3. For qG = 0 and q ≥ 2 take independent Xⱼ and independent copies Xⱼ′. Condition Dⱼ = Xⱼ−Xⱼ′ on a zero total of probability 2^(−d). For 0 < η ≤ 1, one can choose B = B(D) so that the record L of B and all Dⱼ modulo B satisfies E log₂|B| ≤ (1+η)(q−1)d, H(L) ≤ Cq³(q−1)d/η and E ∑ⱼ H₂(Xⱼ mod B) ≤ d+H(L). Each quotient entropy uses the original law of Xⱼ at fixed B, with the outer mean over the conditioned tuple D. -/
theorem ApproximateDuality.Return.rect_verified :
    ApproximateDuality.Return.rect := by sorry
/-- Section 7. For uniform independent binary inputs, an integer lift agreeing with a row offset plus a column offset on a fraction at least ρ > 0 of all pairs has rational rank at least c(ρ)n². -/
theorem ApproximateDuality.Return.walsh_verified :
    ApproximateDuality.Return.walsh := by sorry
/-- Lemma 4.1. For s ≥ 1 and a list in a group killed by q ≥ 2, at least q^C s repetitions give a sum of collision entropy at least 0.9M_s. -/
theorem ApproximateDuality.Spectral.lemNine_verified :
    ApproximateDuality.Spectral.lemNine := by sorry
/-- Section 8. For qG = 0, q ≥ 2 and 0 < β ≤ 1, if every quotient retains at least a fraction β of its log order in collision entropy, at least q^C/β copies reduce the collision entropy deficit from log group order to at most a quarter of its initial value. -/
theorem ApproximateDuality.Spectral.lemRel_verified :
    ApproximateDuality.Spectral.lemRel := by sorry
/-- Section 8. Assume every quotient retains at least 90% of its log order in collision entropy. The squared Fourier magnitudes sum to at most 2^(v/10) on each dual coset of log size v. Write D for the collision entropy deficit from log group order. If, in addition, the sum of the Fourier magnitudes raised to power 2R is at least 2^(D/4) for an integer R ≥ 1, normalizing those powers gives a law with M₈ ≥ 2D. -/
theorem ApproximateDuality.Spectral.tilt_verified :
    ApproximateDuality.Spectral.tilt := by sorry
/-- Lemma 8.2. For qG = 0, q ≥ 2, s ≥ 1, a weight of modulus at most one and u > 0, at most 2^(n−M_s+C K log₂(2+M_s/K)) Fourier coefficients of the weighted sum law have magnitude at least 2^(−u), where K = q^C s u. -/
theorem ApproximateDuality.Spectral.lemSpec_verified :
    ApproximateDuality.Spectral.lemSpec := by sorry
/-- Section 8. For qG = 0, q ≥ 2, s ≥ 1 and T = t/(q^C s) ≥ 8C, the sum of the t-th powers of the absolute Fourier coefficients is at most 2^(n−M_s+8C M_s 2^(−T/(2C))). -/
theorem ApproximateDuality.Spectral.fourierSum_verified :
    ApproximateDuality.Spectral.fourierSum := by sorry
/-- Section 2. For possibly dependent U and V, the mean entropy gain from differencing two independent draws of U conditional on U−V is at most 6I(U;V)+4H(U−V)−2H(U)−2H(V). -/
theorem ApproximateDuality.Tuple.bsgClaim_verified :
    ApproximateDuality.Tuple.bsgClaim := by sorry
/-- Section 2. Modulo the same subgroup, the entropy of V is at most that of U plus H(U+V)−H(U)+I(U;V), even if U and V are dependent. -/
theorem ApproximateDuality.Tuple.moveClaim_verified :
    ApproximateDuality.Tuple.moveClaim := by sorry
/-- Section 2. Condition the tuple on the two observed linear-form values. On average over the coefficient vectors the pair costs at most 2h bits and the remaining mean form entropy is h−j−j′, where j and j′ are respectively the mean mutual information of two forms and the mean mutual information of two forms conditional on a third. -/
theorem ApproximateDuality.Tuple.revealClaim_verified :
    ApproximateDuality.Tuple.revealClaim := by sorry
/-- Section 2. For qG = 0 and q ≥ 2, choose B(v,z,s) from the law of form T_z conditional on the observation T_v = s. With this same subgroup for all w, the entropy of T_w modulo B(v,z,s) under that conditioning averages at most 6Aj+j′ over uniform coefficient vectors v,z,w and s drawn from T_v. The mean log subgroup size is at most h+6Aj, with A = Cq³. -/
theorem ApproximateDuality.Tuple.commonClaim_verified :
    ApproximateDuality.Tuple.commonClaim := by sorry
/-- Section 2. For qG = 0, q ≥ 2 and 0 < η ≤ 1 put δ = η/(100Cq³). Two fixed forms give a label L of entropy at most 4h. Conditional on L, average the form entropies modulo the subgroup chosen from L, then average over L to obtain h′. One can choose the forms and subgroups so that h′ ≤ (1−δ)h and the expected log subgroup size is at most (1+η)(h−h′). -/
theorem ApproximateDuality.Tuple.fixClaim_verified :
    ApproximateDuality.Tuple.fixClaim := by sorry
/-- Section 2. For qG = 0, q ≥ 2, 0 < η ≤ 1 and δ = η/(100Cq³), iteration reduces the mean conditional form entropy in the successive quotients to at most (1−δ)^i h at depth i. The finite history determines the final subgroup and coordinate cosets almost surely. Its entropy is at most 4h/δ and the expected log subgroup size is at most (1+η)h. -/
theorem ApproximateDuality.Tuple.iterationClaim_verified :
    ApproximateDuality.Tuple.iterationClaim := by sorry
/-- Section 4. If qG = 0, q ≥ 2, α > 0 and every coset has mass at most index^(−α), then at least q^C/α independent draws with any fixed signs give a sum of collision entropy at least 0.9 times the log group order. -/
theorem ApproximateDuality.Tuple.signedClaim_verified :
    ApproximateDuality.Tuple.signedClaim := by sorry
/-- Section 4. For independent copies of one law, changing any fixed selection of signs in the sum leaves its collision entropy unchanged. -/
theorem ApproximateDuality.Tuple.signsClaim_verified :
    ApproximateDuality.Tuple.signsClaim := by sorry
/-- Equation (2.1). There is an absolute K ≥ 1 such that for qG = 0, q ≥ 2 and a law of entropy H, some subgroup has quotient entropy at most Kq³Δ and log size at most H+Kq³Δ. Here Δ is the entropy gain from subtracting an independent copy. The Solution uses K = 128. -/
theorem ApproximateDuality.marton_holds :
    ApproximateDuality.marton := by sorry
