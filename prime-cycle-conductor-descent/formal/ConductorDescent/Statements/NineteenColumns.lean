module

public import ConductorDescent.Statements.NineteenCompanions

/-!
# Separating pentagons with columns indexed by the seventh roots

The integer columns are evaluated modulo nineteen when testing independence.
The 3 by 7 display and its ordinary integer minors use the three-set 0, 1, 3.
Complementation is kept explicit for the application to the four-set.
-/

public section

namespace ConductorDescent.Statements

open ConductorDescent.Boundary (cycleBag)

namespace Order19

/-- Indicator of the normalized triple or, when four is true, its complement. -/
@[expose]
def mark (four : Bool) (i : Fin 7) : ℤ :=
  if i = 0 ∨ i = 1 ∨ i = 3 then (if four then 0 else 1) else (if four then 1 else 0)

/-- Sum of the forward and reverse columns at a common centre. -/
@[expose]
def symmetricColumn (four : Bool) (i j : Fin 7) : ℤ := mark four (i + j) + mark four (i - j)

/-- Translate or reflected translate of the chosen indicator. -/
@[expose]
def directedColumn (four : Bool) (p : Bool × Fin 7) (j : Fin 7) : ℤ :=
  mark four (if p.1 then p.2 - j else p.2 + j)

/-- Independence of every set of up to three columns modulo the constant vector. -/
@[expose]
def IndependentTriples {ι : Type} (C : ι → Fin 7 → ℤ) : Prop :=
  ∀ S : Finset ι, S.card ≤ 3 → ∀ (v : ι → ZMod 19) (u : ZMod 19),
    (∀ d, ∑ i ∈ S, v i * (C i d : ZMod 19) = u) → ∀ i ∈ S, v i = 0

/-- Entries after subtracting the value at zero in each column. -/
@[expose]
def reduced (j i : Fin 7) : ℤ := symmetricColumn false i j - symmetricColumn false i 0

/-- Increasing triples of columns, so each absolute minor is counted once. -/
@[expose]
def triples : Finset (Fin 7 × Fin 7 × Fin 7) :=
  Finset.univ.filter fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2

/-- Absolute determinant of three chosen columns in the printed order. -/
@[expose]
def minor (p : Fin 7 × Fin 7 × Fin 7) : ℕ :=
  let a := p.1
  let b := p.2.1
  let c := p.2.2
  Int.natAbs (reduced 1 a * (reduced 2 b * reduced 3 c - reduced 3 b * reduced 2 c) -
    reduced 1 b * (reduced 2 a * reduced 3 c - reduced 3 a * reduced 2 c) +
    reduced 1 c * (reduced 2 a * reduced 3 b - reduced 3 a * reduced 2 b))

/-- A bit in a type with zero and one. -/
@[expose]
def Bit {R : Type} [Zero R] [One R] (u : R) : Prop := u = 0 ∨ u = 1

end Order19

open Order19
open scoped Classical

/-- In a full or punctured pentagon centred at y, take a nonidentity fifth root w.
The letters y*w and y/w occupy distinct sites. Their site difference multiplies
a symmetric column. -/
@[expose]
def SymmetricContributionsAtNineteen : Prop :=
  ∀ D : Multiset ℂ, (∀ z ∈ D, z ∈ roots 7) → ∀ (B : Row) (X : Finset Time),
    ∀ y ∈ roots 7, (atSites B X = cycleBag 5 y ∨ atSites B X = (cycleBag 5 y).erase y) →
    ∀ w ∈ roots 5, w ≠ 1 →
      ∃ x ∈ X, ∃ v ∈ X, x ≠ v ∧ B x = y * w ∧ B v = y * w⁻¹ ∧
        ∀ d ∈ roots 7, variation B D X w w⁻¹ d =
          (x.toAdd - v.toAdd) * ((D.count (y * d) : ZMod 19) + D.count (y / d))

/-- Outside the base case the two directions at a fixed 35th power separate.
The site difference reverses sign on the inverse translate. -/
@[expose]
def DirectedContributionsAtNineteen : Prop :=
  ∀ D : Multiset ℂ, (∀ z ∈ D, z ∈ roots 7) → ∀ (B : Row) (X : Finset Time),
    ∀ w v : ℂ, w ≠ 0 → v ≠ 0 → w ≠ v → w / v ∈ roots 5 → w ^ 35 ≠ (w⁻¹) ^ 35 →
    ∀ y ∈ roots 7,
      (atSites B X = cycleBag 5 (y * w) →
        ∃ x ∈ X, ∃ t ∈ X, x ≠ t ∧ B x = y * w ∧ B t = y * v ∧
          ∀ d ∈ roots 7, variation B D X w v d =
            (x.toAdd - t.toAdd) * (D.count (y * d) : ZMod 19)) ∧
      (atSites B X = cycleBag 5 (y / w) →
        ∃ x ∈ X, ∃ t ∈ X, x ≠ t ∧ B x = y / w ∧ B t = y / v ∧
          ∀ d ∈ roots 7, variation B D X w v d =
            (t.toAdd - x.toAdd) * (D.count (y / d) : ZMod 19))

/-- The other pentagons do not contribute. At the base one can choose inverse
probe letters that also avoid the seven-block of the punctured companion. -/
@[expose]
def OtherContributionsAtNineteen : Prop :=
  ∀ D : Multiset ℂ, (∀ z ∈ D, z ∈ roots 7) → ∀ (B : Row) (X : Finset Time),
    (∀ w v : ℂ, w ≠ 0 → v ≠ 0 → w / v ∈ roots 5 →
      (∀ x ∈ X, B x ^ 35 ≠ w ^ 35 ∧ B x ^ 35 ≠ (w⁻¹) ^ 35) →
      ∀ d ∈ roots 7, variation B D X w v d = 0) ∧
    (∀ w v : ℂ, w ≠ 0 → v ≠ 0 → w ^ 7 ≠ 1 → v ^ 7 ≠ 1 →
      (∀ x ∈ X, B x ∈ roots 7) → ∀ d ∈ roots 7, variation B D X w v d = 0) ∧
    ∀ c : ℂ, c ≠ 0 → atSites B X = cycleBag 7 c →
      ∃ w ∈ roots 5, w ≠ 1 ∧ w ^ 7 ≠ c ^ 7 ∧ (w⁻¹) ^ 7 ≠ c ^ 7 ∧
        ∀ d ∈ roots 7, variation B D X w w⁻¹ d = 0

/-- Every entry of (24.8) and all 35 absolute minor values with multiplicity. -/
@[expose]
def ColumnMinorsAtNineteen : Prop :=
  (List.finRange 7).map (reduced 1) = [-1,-1,2,-2,1,0,1] ∧
  (List.finRange 7).map (reduced 2) = [-2,-1,1,-1,0,2,1] ∧
  (List.finRange 7).map (reduced 3) = [-1,-2,0,-1,2,1,1] ∧
  triples.card = 35 ∧
  triples.val.map minor =
    Multiset.replicate 15 1 + Multiset.replicate 3 2 + Multiset.replicate 6 3 +
    Multiset.replicate 4 4 + Multiset.replicate 3 5 + Multiset.replicate 3 7 + {9}

/-- Each symmetric column is even. Complementation negates it modulo constants,
and all triples are independent in the quotient. -/
@[expose]
def SymmetricIndependenceAtNineteen : Prop :=
  (∀ b i j, symmetricColumn b i (-j) = symmetricColumn b i j) ∧
  (∀ i j, symmetricColumn true i j = 2 - symmetricColumn false i j) ∧
  ∀ b, IndependentTriples (symmetricColumn b)

/-- The fourteen directed columns are distinct. Every triple has two columns
taking all four joint bit values. Every triple is independent modulo constants. -/
@[expose]
def DirectedIndependenceAtNineteen : Prop :=
  (∀ a b c : ZMod 19, (∀ x y, Bit x → Bit y → Bit (a * x + b * y + c)) →
    (a = 0 ∧ b = 0 ∧ Bit c) ∨ (a = 1 ∧ b = 0 ∧ c = 0) ∨
    (a = -1 ∧ b = 0 ∧ c = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = -1 ∧ c = 1)) ∧
  ∀ b, Function.Injective (directedColumn b) ∧
    (∀ S : Finset (Bool × Fin 7), S.card = 3 → ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧
      ∀ x y : ℤ, Bit x → Bit y → ∃ d, directedColumn b i d = x ∧ directedColumn b j d = y) ∧
    IndependentTriples (directedColumn b)

/-- Even without the rest of the pair, the constant moment forces three equal
pentagons in the full case and rules out the three distinct punctured ones. -/
@[expose]
def CoincidentPentagonsAtNineteen : Prop :=
  ∀ k : ℕ, Odd k → ∀ S, DifferenceTriple S → ∀ B : Row,
    (ConstantMoment B (seventhBag Sᶜ) → ∀ a ∈ roots k, ∀ b ∈ roots k, ∀ c ∈ roots k,
      ThreePentagons S B a b c → cycleBag 5 a = cycleBag 5 b ∧ cycleBag 5 a = cycleBag 5 c) ∧
    (ConstantMoment B (seventhBag S) → ¬ B₃ k S B)

/-- In a Legendre pair with a row of type 5+7+7, the column test excludes a
B₃ companion and forces the three pentagons of a B₂ companion to coincide. -/
@[expose]
def RemainingCompanionAtNineteen : Prop :=
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    VanishingRow k A → ∀ S, DifferenceTriple S →
      ¬ B₃ k S B ∧ (B₂ k S B → ∃ a ∈ roots k, ThreePentagons S B a a a)

end ConductorDescent.Statements
