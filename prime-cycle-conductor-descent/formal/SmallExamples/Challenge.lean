module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Conjugate means, missing letters and small examples
-/

public section

namespace ConductorDescent

universe u

/-- Mean over all embeddings, with both embeddings of each complex place. -/
@[expose]
noncomputable def conjugateMean {K : Type u} [Field K] [NumberField K] (x : K) : ℝ :=
  (∑ φ : K →+* ℂ, ‖φ x‖ ^ 2) / (Fintype.card (K →+* ℂ) : ℝ)

/-- Lower bound and rigidity for the mean of a nonzero algebraic integer. -/
theorem mean_square :
  ∀ (K : Type u) [Field K] [NumberField K], ∀ x : K, IsIntegral ℤ x → x ≠ 0 →
    1 ≤ conjugateMean x ∧ (conjugateMean x = 1 ↔ ∃ n : ℕ, 0 < n ∧ x ^ n = 1) := by
  sorry

end ConductorDescent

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

/-- The number of occurrences of `z` in a row. -/
@[expose]
noncomputable def occurrences [Fintype G] (W : G → ℂ) (z : ℂ) : ℕ :=
  (Finset.univ.filter fun x => W x = z).card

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

/-- The subset `𝓝ₖ(G)` in which both rows have sum `-1`. -/
@[expose]
def normalizedPairs (k : ℕ) (G : Type u) [Group G] [Fintype G] :
    Set ((G → ℂ) × (G → ℂ)) :=
  {w | w ∈ legendrePairs k G ∧ rowSum w.1 = -1 ∧ rowSum w.2 = -1}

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

end ConductorDescent.Boundary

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

universe u

/-- In the repeated-prime case the sum is taken over the v coefficients.
At a prime appearing only once use one difference per unordered pair. -/
theorem coefficient_means :
  ∀ (K : Type u) [Field K] [NumberField K] (ι : K →+* ℂ) (v m : ℕ),
    v.Prime → 0 < m → Odd (v * m) →
    ∀ ξ : ℂ, IsPrimitiveRoot ξ (v ^ ((v * m).factorization v)) →
    ∀ b : Fin v → K, (∀ i, ι (b i) ∈ AddSubgroup.closure (roots m)) →
      ‖∑ i, ξ ^ i.val * ι (b i)‖ ^ 2 = 2 →
      (v ∣ m → (∑ i, conjugateMean (b i)) = 2) ∧
      (¬ v ∣ m → (∑ i, ∑ j ∈ Finset.Ioi i, conjugateMean (b i - b j)) = 2 * (v - 1 : ℝ)) := by
  sorry

/-- The six directed differences of a triple run through the nonzero digits. -/
@[expose]
def AllSix (S : Finset (Fin 7)) : Prop :=
  ∀ j : Fin 7, j ≠ 0 → ∃! p : Fin 7 × Fin 7, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 - p.2 = j

/-- The two possible small alphabets for a sum of squared modulus two. -/
@[expose]
def NormTwoTypes (k : ℕ) (z : ℂ) : Prop :=
  (7 ∣ k ∧ ∃ a ∈ roots k, ∃ S : Finset (Fin 7), S.card = 3 ∧ AllSix S ∧
    let ω := Boundary.root 7
    (z = a * ∑ j ∈ S, ω ^ j.val ∨ z = a * ∑ j ∈ Sᶜ, ω ^ j.val)) ∨
  (15 ∣ k ∧ ∃ a ∈ roots k, ∃ w ∈ AddSubgroup.closure (roots 15), z = a * w)

/-- A short row with the indicated sum contains the specified letters.
After deleting these occurrences the remaining multiset splits into cycles. -/
@[expose]
def LiteralSevens (G : Type u) [Fintype G] : Prop :=
  1 < Fintype.card G → Fintype.card G ≤ 27 →
    ∀ k : ℕ, 1 < k → k.minFac = 7 → ∀ B : G → ℂ, IsRow k B → ∀ a ∈ roots k,
      ∀ S : Finset (Fin 7), S.card = 3 → AllSix S → ∀ T ∈ ({S, Sᶜ} : Finset (Finset (Fin 7))),
        let D := T.val.map (fun j => a * Boundary.root 7 ^ j.val)
        rowSum B = D.sum → D ≤ Boundary.rowBag B ∧ PrimePartition k (Boundary.rowBag B - D)

/-- If either row sum vanishes, the other has squared modulus two.
A least prime of at least eleven rules out both cases.
For least prime seven we retain the actual letters of a short companion. -/
theorem vanishing_row_types :
  (∀ k : ℕ, 1 < k → Odd k → ∀ z ∈ AddSubgroup.closure (roots k), ‖z‖ ^ 2 = 2 →
    NormTwoTypes k z) ∧
  (∀ (G : Type u) [Fintype G], LiteralSevens G) ∧
  ∀ (G : Type u) [Group G] [Fintype G] (k : ℕ), 1 < k → Odd k → 1 < Fintype.card G →
    ∀ A B : G → ℂ, (A, B) ∈ legendrePairs k G →
      (rowSum A = 0 → NormTwoTypes k (rowSum B)) ∧
      (rowSum B = 0 → NormTwoTypes k (rowSum A)) ∧
      (11 ≤ k.minFac → rowSum A ≠ 0 ∧ rowSum B ≠ 0) := by
  sorry

end ConductorDescent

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

/-- The cyclic group `Cₙ` in multiplicative notation, so `x * t` is the site `x + t`. -/
abbrev CyclicTime (n : ℕ) := Multiplicative (ZMod n)

end ConductorDescent

namespace ConductorDescent

universe u

/-- All ordered pairs that can be phased to the given normalized pair. -/
@[expose]
def normalizationFibre {G : Type u} [Group G] [Fintype G] (k : ℕ)
    (P : (G → ℂ) × (G → ℂ)) : Set ((G → ℂ) × (G → ℂ)) :=
  {Q ∈ legendrePairs k G | ∃ a ∈ roots k, ∃ b ∈ roots k, (phase a Q.1, phase b Q.2) = P}

end ConductorDescent

namespace ConductorDescent

universe u

/-- The self-overlap at right lag `t` of the sites outside the base coset. -/
@[expose]
noncomputable def outsideOverlap {G : Type u} [Group G] [Fintype G]
    (r : ℕ) (W : G → ℂ) (t : G) : ℕ :=
  (Finset.univ.filter fun x => W x ^ r ≠ 1 ∧ W (x * t) ^ r ≠ 1).card

end ConductorDescent

namespace ConductorDescent

/-- All products of a nonidentity third root and a nonidentity fifth root. -/
@[expose]
def ProductLetters (z : ℂ) : Prop :=
  ∃ u ∈ roots 3, u ≠ 1 ∧ ∃ v ∈ roots 5, v ≠ 1 ∧ z = u * v

/-- The eight products realize equality in the missing-letter bound at order 15. -/
theorem sharp_shortage :
  ∃ Y : Finset ℂ, (∀ z, z ∈ Y ↔ ProductLetters z) ∧
    (∀ z ∈ Y, z ∈ roots 15) ∧ (1 : ℂ) ∉ Y ∧ (∑ z ∈ Y, z) = 1 ∧
    Y.card = 8 ∧ Y.card = (3 - 1) * (5 - 1) := by
  sorry

/-- Encode the specified exponents in the order of the five sites. -/
@[expose]
noncomputable def rowOfFive (ξ : ℂ) (e : Fin 5 → ℕ) (i : CyclicTime 5) : ℂ := ξ ^ e i.toAdd

/-- The overlaps alone do not detect the failure at the second lag. -/
theorem example_lags_at_five :
  ∀ ξ : ℂ, IsPrimitiveRoot ξ 15 →
    let A := rowOfFive ξ ![5, 1, 6, 11, 10]
    let B := rowOfFive ξ ![5, 6, 10, 1, 11]
    let t := (Multiplicative.ofAdd 1 : CyclicTime 5)
    let L := correctedList A B t
    let M := correctedList A B (t * t)
    IsRow 15 A ∧ IsRow 15 B ∧ rowSum A = -1 ∧ rowSum B = -1 ∧
    (∀ i, A i ^ 3 ≠ 1 ↔ i.toAdd ∈ ({1, 2, 3} : Finset (ZMod 5))) ∧
    (∀ i, B i ^ 3 ≠ 1 ↔ i.toAdd ∈ ({1, 3, 4} : Finset (ZMod 5))) ∧
    (∀ s : CyclicTime 5, s ≠ 1 → outsideOverlap 3 A s + outsideOverlap 3 B s = 3) ∧
    SplitsIntoCycles 4 3 L ∧
    (∀ j : Fin 15, occurrences L (ξ ^ j.val) =
      if j.val % 5 = 0 then 2 else if j.val % 5 ∈ [1, 4] then 1 else 0) ∧
    0 < occurrences M (ξ ^ 6) ∧ 0 < occurrences M (ξ ^ 11) ∧
    occurrences M ξ = 0 ∧ ¬ SplitsIntoCycles 4 3 M := by
  sorry

/-- Ordered counts before and after restriction to normalized ternary pairs. -/
theorem ordered_at_eight :
  let T := normalizedPairs 3 (CyclicTime 8)
  let N := normalizedPairs 15 (CyclicTime 8)
  T.encard = 384 ∧ N.encard = 2432 ∧
    (legendrePairs 15 (CyclicTime 8)).encard = 547200 ∧
    (⋃ P ∈ T, normalizationFibre 15 P).encard = 86400 := by
  sorry

end ConductorDescent
