module

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# When one row has zero sum at order nineteen
-/

public section

namespace ConductorDescent

universe u

variable {G : Type u}

/-- The alphabet `μₖ` of complex `k`th roots of unity. -/
@[expose]
def roots (k : ℕ) : Set ℂ := {z | z ^ k = 1}

/-- A row over `μₖ` takes all its values in that alphabet. -/
@[expose]
def IsRow (k : ℕ) (W : G → ℂ) : Prop := ∀ x, W x ∈ roots k

/-- The sum of the entries of a row. -/
@[expose]
noncomputable def rowSum [Fintype G] (W : G → ℂ) : ℂ := ∑ x, W x

/-- Multiplication of all entries by one complex number. -/
@[expose]
def phase (a : ℂ) (W : G → ℂ) : G → ℂ := fun x => a * W x

/-- The autocorrelation at right lag `t`, conjugating the entry at `x * t`. -/
@[expose]
noncomputable def autocorrelation [Group G] [Fintype G] (W : G → ℂ) (t : G) : ℂ :=
  ∑ x, W x * star (W (x * t))

/-- The set `𝓛ₖ(G)` of ordered Legendre pairs over `μₖ`. -/
@[expose]
def legendrePairs (k : ℕ) (G : Type u) [Group G] [Fintype G] :
    Set ((G → ℂ) × (G → ℂ)) :=
  {w | IsRow k w.1 ∧ IsRow k w.2 ∧
    ∀ t : G, t ≠ 1 → autocorrelation w.1 t + autocorrelation w.2 t = -2}

end ConductorDescent

namespace ConductorDescent

/-- The cyclic group `Cₙ` in multiplicative notation, so `x * t` is the site `x + t`. -/
abbrev CyclicTime (n : ℕ) := Multiplicative (ZMod n)

end ConductorDescent

namespace ConductorDescent.Boundary

universe u

/-- The standard generator of `μₖ` for positive `k`. -/
@[expose]
noncomputable def root (k : ℕ) : ℂ := Complex.exp (((2 : ℕ) : ℂ) * Real.pi * Complex.I / (k : ℂ))

/-- The multiset of entries, retaining every repetition. -/
@[expose]
noncomputable def rowBag {I : Type u} [Fintype I] (A : I → ℂ) : Multiset ℂ :=
  Finset.univ.val.map A

/-- The `q`th roots translated by the multiplier `θ`. -/
@[expose]
noncomputable def cycleBag (q : ℕ) (θ : ℂ) : Multiset ℂ :=
  rowBag (fun i : Fin q => θ * root q ^ i.val)

end ConductorDescent.Boundary

namespace ConductorDescent

universe u

/-- Adjoin one occurrence of `1` to the row, at the new index `none`. -/
@[expose]
def completedRow {G : Type u} (W : G → ℂ) : Option G → ℂ :=
  fun x => x.elim 1 W

/-- Pool the two rows' products at right lag `t`, adjoining two occurrences of `1`. -/
@[expose]
def correctedList {G : Type u} [Group G] (A B : G → ℂ) (t : G) :
    Option G ⊕ Option G → ℂ :=
  Sum.elim (completedRow fun x => A x * star (A (x * t)))
    (completedRow fun x => B x * star (B (x * t)))

/-- A partition into `h` cycles of length `r` uses each occurrence exactly once.
Each cycle has its own phase of modulus one and one copy of each rotated root. -/
@[expose]
def SplitsIntoCycles {ι : Type u} (h r : ℕ) (W : ι → ℂ) : Prop :=
  ∃ c : Fin h → ℂ, (∀ i, ‖c i‖ = 1) ∧
    ∃ e : (Fin h × ↥(roots r)) ≃ ι, ∀ i z, W (e (i, z)) = c i * (z : ℂ)

end ConductorDescent

namespace ConductorDescent

universe u

/-- For a prime divisor `r` of a positive `k`, project onto the roots of
`r`-power order. The exponent is zero modulo `b` and one modulo `d`. -/
@[expose]
noncomputable def primaryProjection (k r : ℕ) (z : ℂ) : ℂ :=
  let d := r ^ k.factorization r
  let b := k / d
  z ^ (b * ((b : ZMod d)⁻¹).val)

end ConductorDescent

namespace ConductorDescent

/-- The list is the multiset sum of translated cycles with prime lengths dividing `k`. -/
@[expose]
def PrimePartition (k : ℕ) (X : Multiset ℂ) : Prop :=
  ∃ b : ℕ, ∃ r : Fin b → ℕ, ∃ c ω : Fin b → ℂ,
    (∀ i, (r i).Prime ∧ r i ∣ k ∧ c i ∈ roots k ∧ IsPrimitiveRoot (ω i) (r i)) ∧
    X = ∑ i : Fin b, (Finset.univ : Finset (Fin (r i))).val.map
      (fun j => c i * ω i ^ j.val)

end ConductorDescent

namespace ConductorDescent

open Boundary (rowBag cycleBag)

universe u

open scoped Classical

/-- The first coordinate is the length, the second is a root on the cycle. -/
abbrev CycleData := ℕ × ℂ

/-- A list of prime cycles covering the given multiset, with repetitions. -/
@[expose]
def Decomposes (k : ℕ) (X : Multiset ℂ) (L : List CycleData) : Prop :=
  (∀ c ∈ L, c.1.Prime ∧ c.1 ∣ k ∧ c.2 ∈ roots k) ∧ X = (L.map fun c => cycleBag c.1 c.2).sum

/-- The projection that forgets only the q-primary component of a letter. -/
@[expose]
noncomputable def deletePrimary (k q : ℕ) (z : ℂ) : ℂ := z * star (primaryProjection k q z)

end ConductorDescent

namespace ConductorDescent.Statements

open ConductorDescent.Boundary (rowBag cycleBag)

namespace Order19

/-- Sites with multiplication denoting addition of times. -/
abbrev Time := CyclicTime 19

/-- Use the same witness for arithmetic on the time group in each statement. -/
scoped instance timeNeZero : NeZero 19 := inferInstance

/-- A row, before choosing an alphabet or a normalizing phase. -/
abbrev Row := Time → ℂ

end Order19

open Order19

end ConductorDescent.Statements

namespace ConductorDescent.Statements

open ConductorDescent.Boundary (rowBag cycleBag)

namespace Order19

open scoped Classical

/-- Arithmetic on the positions of the seven-cycle. -/
scoped instance seventhNeZero : NeZero 7 := inferInstance

/-- The six directed differences between distinct members of a three-set run through
the six nonzero residues. The first three exponents may be taken as 0, 1, 3
after changing the origin and primitive root. -/
@[expose]
def DifferenceTriple (S : Finset (Fin 7)) : Prop :=
  S.card = 3 ∧ (∀ d : Fin 7, d ≠ 0 → (S.filter fun i => i + d ∈ S).card = 1) ∧
  ∃ x d : Fin 7, d ≠ 0 ∧ S = {x, x + d, x + 3 * d}

/-- The specified seventh roots, one occurrence of each. -/
@[expose]
noncomputable def seventhBag (S : Finset (Fin 7)) : Multiset ℂ :=
  S.val.map fun i => Boundary.root 7 ^ i.val

/-- For each occurrence of `y` in `D`, form its pentagon and remove one copy of `y`. -/
@[expose]
noncomputable def punctures (D : Multiset ℂ) : Multiset ℂ :=
  (D.map fun y => (cycleBag 5 y).erase y).sum

/-- The vanishing row A of type 5 + 7 + 7. -/
@[expose]
def VanishingRow (k : ℕ) (A : Row) : Prop :=
  5 ∣ k ∧ 7 ∣ k ∧ ∃ a ∈ roots k, ∃ b ∈ roots k, ∃ c ∈ roots k,
    rowBag A = cycleBag 5 a + (cycleBag 7 b + cycleBag 7 c)

/-- The first companion, containing a single pentagon beside an eleven-cycle. -/
@[expose]
def B₁ (k : ℕ) (S : Finset (Fin 7)) (B : Row) : Prop :=
  11 ∣ k ∧ ∃ a ∈ roots k, ∃ b ∈ roots k,
    rowBag B = seventhBag S + (cycleBag 5 a + cycleBag 11 b)

/-- The second companion with its three pentagons individually specified. -/
@[expose]
def ThreePentagons (S : Finset (Fin 7)) (B : Row) (a b c : ℂ) : Prop :=
  rowBag B = seventhBag Sᶜ + (cycleBag 5 a + (cycleBag 5 b + cycleBag 5 c))

/-- The second companion, with three full pentagons. -/
@[expose]
def B₂ (k : ℕ) (S : Finset (Fin 7)) (B : Row) : Prop :=
  ∃ a ∈ roots k, ∃ b ∈ roots k, ∃ c ∈ roots k, ThreePentagons S B a b c

/-- The third companion, with three punctured pentagons beside a seven-cycle. -/
@[expose]
def B₃ (k : ℕ) (S : Finset (Fin 7)) (B : Row) : Prop :=
  ∃ b ∈ roots k, rowBag B = punctures (seventhBag S) + cycleBag 7 b

/-- The multiset of letters carried at the specified physical sites. -/
@[expose]
noncomputable def atSites (B : Row) (X : Finset Time) : Multiset ℂ := X.val.map B

/-- The first moment contributed by the specified sites, valued in the time field. -/
@[expose]
noncomputable def moment (B : Row) (D : Multiset ℂ) (X : Finset Time) (z : ℂ) : ZMod 19 :=
  ∑ x ∈ X, x.toAdd * ((D.count (z * B x) : ZMod 19) - D.count (z⁻¹ * B x))

/-- The comparison at two letters, restricted to the chosen sites. -/
@[expose]
noncomputable def variation (B : Row) (D : Multiset ℂ) (X : Finset Time)
    (w v d : ℂ) : ZMod 19 := moment B D X (d / w) - moment B D X (d / v)

/-- Constancy in d across all seven roots as in (24.7). -/
@[expose]
def ConstantMoment (B : Row) (D : Multiset ℂ) : Prop :=
  ∀ w v : ℂ, w ≠ 0 → v ≠ 0 → w / v ∈ roots 5 →
    ∃ c, ∀ d ∈ roots 7, variation B D Finset.univ w v d = c

/-- Distinct cosets of μ₃₅ visited by the row, represented by 35th powers. -/
@[expose]
noncomputable def cosets35 (W : Row) : Finset ℂ := Finset.univ.image (fun x => W x ^ 35)

end Order19

open Order19

/-- The vanishing inventories at nineteen and the deletion test ruling out
one full nineteen-cycle. The bound includes the two corrections. -/
theorem vanishing_inventories_at_nineteen :
  ∀ k : ℕ, Odd k → 5 = k.minFac →
    (∀ A : Row, IsRow k A → rowSum A = 0 →
      VanishingRow k A ∨ (19 ∣ k ∧ ∃ a ∈ roots k, rowBag A = cycleBag 19 a)) ∧
    (19 ∣ k → ∀ A : Row, ∀ a ∈ roots k, rowBag A = cycleBag 19 a →
      ‖rowSum (deletePrimary k 19 ∘ A)‖ ^ 2 = (19 : ℝ) ^ 2) ∧
    ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
      ‖rowSum (deletePrimary k 19 ∘ A)‖ ^ 2 + ‖rowSum (deletePrimary k 19 ∘ B)‖ ^ 2 ≤
        2 + 19 * (18 : ℝ) := by
  sorry

/-- Completing the companion by adding the complementary seventh roots gives
a vanishing list of length 23 or 22, respectively, with the stated physical rows. -/
theorem companion_completions_at_nineteen :
  ∀ k : ℕ, Odd k → 5 = k.minFac → 7 ∣ k → ∀ S, DifferenceTriple S →
    ∀ B : Row, IsRow k B →
      (rowSum B = (seventhBag S).sum →
        (rowBag B + seventhBag Sᶜ).card = 23 ∧
        PrimePartition k (rowBag B + seventhBag Sᶜ) ∧ B₁ k S B) ∧
      (rowSum B = (seventhBag Sᶜ).sum →
        (rowBag B + seventhBag S).card = 22 ∧
        PrimePartition k (rowBag B + seventhBag S) ∧ (B₂ k S B ∨ B₃ k S B)) := by
  sorry

/-- If the first row sum of a Legendre pair vanishes, the second row can
be phased to one of the three stated inventories. -/
theorem vanishing_companions_at_nineteen :
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    rowSum A = 0 → VanishingRow k A ∧ ∃ a ∈ roots k, ∃ S, DifferenceTriple S ∧
      (B₁ k S (phase a B) ∨ B₂ k S (phase a B) ∨ B₃ k S (phase a B)) := by
  sorry

/-- In a Legendre pair, a row of type 5+7+7 rules out a companion of type B₁. -/
theorem eleven_companion_at_nineteen :
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    VanishingRow k A → ∀ S, DifferenceTriple S → ¬ B₁ k S B := by
  sorry

/-- For a Legendre pair with a row of type 5+7+7, the moment comparison uses
the four-set for full pentagons and its complement for punctured ones. -/
theorem constant_moment_at_nineteen :
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    VanishingRow k A → ∀ S, DifferenceTriple S →
      (B₂ k S B → (cosets35 B).card ≤ 4 ∧ ConstantMoment B (seventhBag Sᶜ)) ∧
      (B₃ k S B → (cosets35 B).card ≤ 2 ∧ ConstantMoment B (seventhBag S)) := by
  sorry

end ConductorDescent.Statements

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
theorem symmetric_contributions_at_nineteen :
  ∀ D : Multiset ℂ, (∀ z ∈ D, z ∈ roots 7) → ∀ (B : Row) (X : Finset Time),
    ∀ y ∈ roots 7, (atSites B X = cycleBag 5 y ∨ atSites B X = (cycleBag 5 y).erase y) →
    ∀ w ∈ roots 5, w ≠ 1 →
      ∃ x ∈ X, ∃ v ∈ X, x ≠ v ∧ B x = y * w ∧ B v = y * w⁻¹ ∧
        ∀ d ∈ roots 7, variation B D X w w⁻¹ d =
          (x.toAdd - v.toAdd) * ((D.count (y * d) : ZMod 19) + D.count (y / d)) := by
  sorry

/-- Outside the base case the two directions at a fixed 35th power separate.
The site difference reverses sign on the inverse translate. -/
theorem directed_contributions_at_nineteen :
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
            (t.toAdd - x.toAdd) * (D.count (y / d) : ZMod 19)) := by
  sorry

/-- The other pentagons do not contribute. At the base one can choose inverse
probe letters that also avoid the seven-block of the punctured companion. -/
theorem other_contributions_at_nineteen :
  ∀ D : Multiset ℂ, (∀ z ∈ D, z ∈ roots 7) → ∀ (B : Row) (X : Finset Time),
    (∀ w v : ℂ, w ≠ 0 → v ≠ 0 → w / v ∈ roots 5 →
      (∀ x ∈ X, B x ^ 35 ≠ w ^ 35 ∧ B x ^ 35 ≠ (w⁻¹) ^ 35) →
      ∀ d ∈ roots 7, variation B D X w v d = 0) ∧
    (∀ w v : ℂ, w ≠ 0 → v ≠ 0 → w ^ 7 ≠ 1 → v ^ 7 ≠ 1 →
      (∀ x ∈ X, B x ∈ roots 7) → ∀ d ∈ roots 7, variation B D X w v d = 0) ∧
    ∀ c : ℂ, c ≠ 0 → atSites B X = cycleBag 7 c →
      ∃ w ∈ roots 5, w ≠ 1 ∧ w ^ 7 ≠ c ^ 7 ∧ (w⁻¹) ^ 7 ≠ c ^ 7 ∧
        ∀ d ∈ roots 7, variation B D X w w⁻¹ d = 0 := by
  sorry

/-- Every entry of (24.8) and all 35 absolute minor values with multiplicity. -/
theorem column_minors_at_nineteen :
  (List.finRange 7).map (reduced 1) = [-1,-1,2,-2,1,0,1] ∧
  (List.finRange 7).map (reduced 2) = [-2,-1,1,-1,0,2,1] ∧
  (List.finRange 7).map (reduced 3) = [-1,-2,0,-1,2,1,1] ∧
  triples.card = 35 ∧
  triples.val.map minor =
    Multiset.replicate 15 1 + Multiset.replicate 3 2 + Multiset.replicate 6 3 +
    Multiset.replicate 4 4 + Multiset.replicate 3 5 + Multiset.replicate 3 7 + {9} := by
  sorry

/-- Each symmetric column is even. Complementation negates it modulo constants,
and all triples are independent in the quotient. -/
theorem symmetric_independence_at_nineteen :
  (∀ b i j, symmetricColumn b i (-j) = symmetricColumn b i j) ∧
  (∀ i j, symmetricColumn true i j = 2 - symmetricColumn false i j) ∧
  ∀ b, IndependentTriples (symmetricColumn b) := by
  sorry

/-- The fourteen directed columns are distinct. Every triple has two columns
taking all four joint bit values. Every triple is independent modulo constants. -/
theorem directed_independence_at_nineteen :
  (∀ a b c : ZMod 19, (∀ x y, Bit x → Bit y → Bit (a * x + b * y + c)) →
    (a = 0 ∧ b = 0 ∧ Bit c) ∨ (a = 1 ∧ b = 0 ∧ c = 0) ∨
    (a = -1 ∧ b = 0 ∧ c = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = -1 ∧ c = 1)) ∧
  ∀ b, Function.Injective (directedColumn b) ∧
    (∀ S : Finset (Bool × Fin 7), S.card = 3 → ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧
      ∀ x y : ℤ, Bit x → Bit y → ∃ d, directedColumn b i d = x ∧ directedColumn b j d = y) ∧
    IndependentTriples (directedColumn b) := by
  sorry

/-- Even without the rest of the pair, the constant moment forces three equal
pentagons in the full case and rules out the three distinct punctured ones. -/
theorem coincident_pentagons_at_nineteen :
  ∀ k : ℕ, Odd k → ∀ S, DifferenceTriple S → ∀ B : Row,
    (ConstantMoment B (seventhBag Sᶜ) → ∀ a ∈ roots k, ∀ b ∈ roots k, ∀ c ∈ roots k,
      ThreePentagons S B a b c → cycleBag 5 a = cycleBag 5 b ∧ cycleBag 5 a = cycleBag 5 c) ∧
    (ConstantMoment B (seventhBag S) → ¬ B₃ k S B) := by
  sorry

/-- In a Legendre pair with a row of type 5+7+7, the column test excludes a
B₃ companion and forces the three pentagons of a B₂ companion to coincide. -/
theorem remaining_companion_at_nineteen :
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    VanishingRow k A → ∀ S, DifferenceTriple S →
      ¬ B₃ k S B ∧ (B₂ k S B → ∃ a ∈ roots k, ThreePentagons S B a a a) := by
  sorry

end ConductorDescent.Statements

namespace ConductorDescent.Interval

/-- The number of occurrences having the specified qth power. -/
@[expose]
noncomputable def powerCount (q : ℕ) (z : ℂ) (X : Multiset ℂ) : ℕ :=
  (X.map (· ^ q)).count z

end ConductorDescent.Interval

namespace ConductorDescent.Statements

open ConductorDescent.Boundary (rowBag)
open ConductorDescent.Interval renaming powerCount → countPower

namespace Order19

open scoped Classical

/-- Ordered seventh-power agreements over the whole square of sites. -/
@[expose]
noncomputable def agreements (A : Row) : ℕ :=
  (Finset.univ.filter fun p : Time × Time => A p.1 ^ 7 = A p.2 ^ 7).card

/-- The seventh-power agreements contributed by a corrected list. -/
@[expose]
noncomputable def correctedAgreements (A B : Row) (t : Time) : ℕ :=
  countPower 7 1 (rowBag (correctedList A B t))

/-- Total corrected seventh-power agreements over the eighteen nonidentity lags. -/
@[expose]
noncomputable def totalAgreements (A B : Row) : ℕ :=
  ∑ t ∈ Finset.univ.erase 1, correctedAgreements A B t

/-- All ratio labels modulo the 35th roots, including the corrections. -/
@[expose]
def ratioLabels (A B : Row) : Set ℂ :=
  {z | ∃ t : Time, ∃ w ∈ rowBag (correctedList A B t), w ^ 35 = z}

end Order19

open Order19

/-- The three coincident pentagons force at least thirteen fifth-power agreements
in each corrected list. A split into one pentagon and five heptagons allows at
most ten. The two rows supply at most nine ratio labels. -/
theorem repeated_block_bounds_at_nineteen :
  (∀ k : ℕ, Odd k → 5 = k.minFac → ∀ X L, Decomposes k X L →
    (L.map Prod.fst).Perm [5,7,7,7,7,7] → countPower 5 1 X ≤ 10) ∧
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row,
    IsRow k A → IsRow k B → VanishingRow k A → ∀ S, DifferenceTriple S →
    ∀ a ∈ roots k, ThreePentagons S B a a a →
      15 ≤ countPower 5 (a ^ 5) (rowBag B) ∧
      (∀ t, 13 ≤ countPower 5 1 (rowBag (correctedList A B t))) ∧
      (cosets35 A).card ≤ 3 ∧ (cosets35 B).card ≤ 2 ∧ (ratioLabels A B).encard ≤ 9 := by
  sorry

/-- The rows give the lower bound before any use of the lag conditions.
Removing both diagonals and inserting the corrections leaves at least 162. -/
theorem agreement_floor_at_nineteen :
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row,
    IsRow k A → IsRow k B → VanishingRow k A → ∀ S, DifferenceTriple S →
    ∀ a ∈ roots k, ThreePentagons S B a a a →
      2 * 49 + 5 ≤ agreements A ∧ 16 + 5 * 9 ≤ agreements B ∧
      totalAgreements A B + 2 = agreements A + agreements B ∧
      162 ≤ totalAgreements A B := by
  sorry

/-- With the vanishing first row and three equal pentagons in the companion,
each nonidentity lag of a pair must split into eight pentagons. At most eight
seventh-power agreements per lag give at most 144 in total, short of 162. -/
theorem agreement_ceiling_at_nineteen :
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    VanishingRow k A → ∀ S, DifferenceTriple S → ∀ a ∈ roots k, ThreePentagons S B a a a →
      (∀ t : Time, t ≠ 1 → SplitsIntoCycles 8 5 (correctedList A B t) ∧
        (∀ L, Decomposes k (rowBag (correctedList A B t)) L →
          (L.map Prod.fst).Perm [5,5,5,5,5,5,5,5]) ∧
        correctedAgreements A B t ≤ 8) ∧
      totalAgreements A B ≤ 18 * 8 ∧ 162 ≤ totalAgreements A B := by
  sorry

/-- No row of a pair with least prime divisor five can vanish at length nineteen. -/
theorem vanishing_exclusion_at_nineteen :
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    rowSum A ≠ 0 ∧ rowSum B ≠ 0 := by
  sorry

end ConductorDescent.Statements
