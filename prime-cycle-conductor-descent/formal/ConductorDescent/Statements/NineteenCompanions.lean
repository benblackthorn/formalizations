module

public import ConductorDescent.Statements.NineteenSplittings

/-!
# The three physical companions of a vanishing row

S is the three-set of seventh exponents. Its complement supplies the four
letters of the second companion. In the third companion the three missing
letters are those of S itself. All sums and deletions respect multiplicity.
-/

public section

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
@[expose]
def VanishingInventoriesAtNineteen : Prop :=
  ∀ k : ℕ, Odd k → 5 = k.minFac →
    (∀ A : Row, IsRow k A → rowSum A = 0 →
      VanishingRow k A ∨ (19 ∣ k ∧ ∃ a ∈ roots k, rowBag A = cycleBag 19 a)) ∧
    (19 ∣ k → ∀ A : Row, ∀ a ∈ roots k, rowBag A = cycleBag 19 a →
      ‖rowSum (deletePrimary k 19 ∘ A)‖ ^ 2 = (19 : ℝ) ^ 2) ∧
    ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
      ‖rowSum (deletePrimary k 19 ∘ A)‖ ^ 2 + ‖rowSum (deletePrimary k 19 ∘ B)‖ ^ 2 ≤
        2 + 19 * (18 : ℝ)

/-- Completing the companion by adding the complementary seventh roots gives
a vanishing list of length 23 or 22, respectively, with the stated physical rows. -/
@[expose]
def CompanionCompletionsAtNineteen : Prop :=
  ∀ k : ℕ, Odd k → 5 = k.minFac → 7 ∣ k → ∀ S, DifferenceTriple S →
    ∀ B : Row, IsRow k B →
      (rowSum B = (seventhBag S).sum →
        (rowBag B + seventhBag Sᶜ).card = 23 ∧
        PrimePartition k (rowBag B + seventhBag Sᶜ) ∧ B₁ k S B) ∧
      (rowSum B = (seventhBag Sᶜ).sum →
        (rowBag B + seventhBag S).card = 22 ∧
        PrimePartition k (rowBag B + seventhBag S) ∧ (B₂ k S B ∨ B₃ k S B))

/-- If the first row sum of a Legendre pair vanishes, the second row can
be phased to one of the three stated inventories. -/
@[expose]
def VanishingCompanionsAtNineteen : Prop :=
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    rowSum A = 0 → VanishingRow k A ∧ ∃ a ∈ roots k, ∃ S, DifferenceTriple S ∧
      (B₁ k S (phase a B) ∨ B₂ k S (phase a B) ∨ B₃ k S (phase a B))

/-- In a Legendre pair, a row of type 5+7+7 rules out a companion of type B₁. -/
@[expose]
def ElevenCompanionAtNineteen : Prop :=
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    VanishingRow k A → ∀ S, DifferenceTriple S → ¬ B₁ k S B

/-- For a Legendre pair with a row of type 5+7+7, the moment comparison uses
the four-set for full pentagons and its complement for punctured ones. -/
@[expose]
def ConstantMomentAtNineteen : Prop :=
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    VanishingRow k A → ∀ S, DifferenceTriple S →
      (B₂ k S B → (cosets35 B).card ≤ 4 ∧ ConstantMoment B (seventhBag Sᶜ)) ∧
      (B₃ k S B → (cosets35 B).card ≤ 2 ∧ ConstantMoment B (seventhBag S))

end ConductorDescent.Statements
