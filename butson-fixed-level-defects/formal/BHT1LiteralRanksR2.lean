module

public import BHP3OrderedCells
public import BHC5OrdinaryTrace
public import BHT1LiteralGram
public import BHT1RowIntertwiner
public import BHT1ClaimCoefficients
public import BHC5RealRows
public import BHC5WordFixed
public import BHT1DiagonalRanks
public import BHC5RationalRows

public section

/- Row-space descent and the actual closed diagonal action. C and G
   are recovered by their defining sets of letters. Both readings
   use the indicated closed subgroup, not a moment limit. -/
namespace Butson.TensorScale.Literal

open Butson.SheetMeasure
open BHP3Rect.Numbered (rows)
open Moments (tensor fixed letters_iff)
open Physical (Balanced words)
open Cyclo (twist stack real_dimension rational_dimension)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Full defect of the ordinary tensor power over the embedded field. -/
@[expose] noncomputable def full {K : Type} [Field K] (σ : K →+* ℂ)
    (H : Matrix I I ℂ) (r : ℕ) : ℝ :=
  (Module.finrank K (rows σ (tensor r H)) : ℝ)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Nonempty I] {q : ℕ} [NeZero q] {ξ : ℂ}

theorem closure_read (e : I × I ≃ J) {H : Matrix I I ℂ}
    (hz : IsPrimitiveRoot ξ q) (ht : ∀ i j, H i j ^ q = 1) (h : Balanced H)
    (A : G →* Matrix J J ℂ) (b : (ZMod q)ˣ → G)
    (ca : ∀ i j, Continuous fun g => A g i j)
    (read : ∀ u x y, rectangle (twist H u) x y = A (b u) (e x) (e y)) :
    full Complex.ofRealHom H = ranks (A.comp (words {b 1}).subtype) ∧
    full (Rat.castHom ℂ) H = ranks (A.comp (words (Set.range b)).subtype) := by
  have hb := all_balanced hz ht h
  constructor
  · funext r
    let V := fixed ((tensor r).comp (A.comp (words {b 1}).subtype))
    let U := rows (RingHom.id ℂ) (tensor r H)
    have eq (Y : Matrix (Fin r → I) (Fin r → I) ℂ) : Y ∈ U ↔ pack e r Y ∈ V := by
      have rhs := letters_iff A ca {b 1} r (pack e r Y)
      have lhs := row_letter e r (read 1) (hb 1) Y
      rw [one_twist (tower_roots ht r)] at lhs
      constructor
      · intro y
        refine rhs.mpr ?_
        intro g hg
        have ge : g = b 1 := Set.mem_singleton_iff.mp hg
        rw [ge]
        exact lhs.mp y
      · intro y
        exact lhs.mpr (rhs.mp y _ (Set.mem_singleton _))
    exact congrArg (fun n : ℕ => (n : ℝ))
      ((real_dimension (tensor r H)).trans (transfer e r U V eq).finrank_eq)
  · funext r
    let V := fixed ((tensor r).comp (A.comp (words (Set.range b)).subtype))
    have eq (Y : Matrix (Fin r → I) (Fin r → I) ℂ) :
        Y ∈ stack q (tensor r H) ↔ pack e r Y ∈ V := by
      have rhs := letters_iff A ca (Set.range b) r (pack e r Y)
      change (∀ u : (ZMod q)ˣ, Y ∈ rows (RingHom.id ℂ) (twist (tensor r H) u)) ↔ _
      constructor
      · intro y
        refine rhs.mpr ?_
        rintro _ ⟨u,rfl⟩
        exact (row_letter e r (read u) (hb u) Y).mp (y u)
      · intro y u
        exact (row_letter e r (read u) (hb u) Y).mpr (rhs.mp y _ ⟨u,rfl⟩)
    exact congrArg (fun n : ℕ => (n : ℝ))
      ((rational_dimension hz (tensor r H) (tower_roots ht r)).trans
        (transfer e r (stack q (tensor r H)) V eq).finrank_eq)

theorem pair_read {H : Matrix I I ℂ}
    (hz : IsPrimitiveRoot ξ q) (ht : ∀ i j, H i j ^ q = 1) (h : Balanced H)
    (A : G →* Matrix (I × I) (I × I) ℂ) (b : (ZMod q)ˣ → G)
    (ca : ∀ i j, Continuous fun g => A g i j)
    (read : ∀ u, A (b u) = rectangle (twist H u)) :
    full Complex.ofRealHom (pair H) = ranks (pairAction (A.comp (words {b 1}).subtype)) ∧
    full (Rat.castHom ℂ) (pair H) = ranks (pairAction (A.comp (words (Set.range b)).subtype)) :=
  closure_read (regroup I) hz (pair_roots ht) (pair_balanced h)
    (pairAction A) b (pair_continuous A ca) (lift_pair read)

theorem ordinary_read {H : Matrix I I ℂ}
    (hz : IsPrimitiveRoot ξ q) (ht : ∀ i j, H i j ^ q = 1) (h : Balanced H)
    (A : G →* Matrix (I × I) (I × I) ℂ) (b : (ZMod q)ˣ → G)
    (ca : ∀ i j, Continuous fun g => A g i j)
    (read : ∀ u, A (b u) = rectangle (twist H u)) :
    full Complex.ofRealHom H = ranks (A.comp (words {b 1}).subtype) ∧
    full (Rat.castHom ℂ) H = ranks (A.comp (words (Set.range b)).subtype) :=
  closure_read (Equiv.refl (I × I)) hz ht h A b ca
    (fun u x y => by rw [read]; rfl)

end Butson.TensorScale.Literal
