module

public import BHP9ClockShift
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Pi

public section

/- A single slot is a product of a seed site and a clock site, but its
   ordered physical labels need not be stored in that product order. -/
noncomputable section
namespace BHP9.Clock.ProductFrame
open Butson.SheetMeasure.Moments (tensor)

/-- Complex amplitude at each index word of the tensor power. -/
abbrev Signals (J : Type) (r : ℕ) := (Fin r → J) → ℂ
/-- Seed-word amplitudes grouped by their Fourier frequency word. -/
abbrev Columns (I C : Type) (r : ℕ) := (Fin r → C) → Signals I r

variable {I C J : Type} {r : ℕ}

/-- Project an index word onto its seed coordinates. -/
@[expose] def seedPart (e : J ≃ I × C) (x : Fin r → J) : Fin r → I :=
  fun i => (e (x i)).1

/-- Project an index word onto its Fourier coordinates. -/
@[expose] def clockPart (e : J ≃ I × C) (x : Fin r → J) : Fin r → C :=
  fun i => (e (x i)).2

/-- Combine a seed word and a Fourier word into one tensor index, letter by letter. -/
@[expose] def pack (e : J ≃ I × C) (r : ℕ) :
    ((Fin r → I) × (Fin r → C)) ≃ (Fin r → J) where
  toFun p i := e.symm (p.1 i, p.2 i)
  invFun x := (seedPart e x, clockPart e x)
  left_inv p := by
    apply Prod.ext
    · funext i
      exact congrArg Prod.fst (e.apply_symm_apply (p.1 i,p.2 i))
    · funext i
      exact congrArg Prod.snd (e.apply_symm_apply (p.1 i,p.2 i))
  right_inv x := funext fun i => e.symm_apply_apply (x i)

theorem seed_pack (e : J ≃ I × C) (y : Fin r → I) (c : Fin r → C) :
    seedPart e (pack e r (y,c)) = y :=
  congrArg Prod.fst ((pack e r).symm_apply_apply (y,c))

theorem clock_pack (e : J ≃ I × C) (y : Fin r → I) (c : Fin r → C) :
    clockPart e (pack e r (y,c)) = c :=
  congrArg Prod.snd ((pack e r).symm_apply_apply (y,c))

theorem pack_both (e : J ≃ I × C) (x : Fin r → J) :
    pack e r (seedPart e x, clockPart e x) = x :=
  (pack e r).apply_symm_apply x

variable [Fintype C] [DecidableEq C]

/-- Synthesize physical amplitudes by transforming the Fourier word at each fixed seed word. -/
@[expose] def up (e : J ≃ I × C) (E : Matrix C C ℂ) (r : ℕ) (v : Columns I C r) :
    Signals J r :=
  fun x => (tensor r E).mulVec (fun z => v z (seedPart e x)) (clockPart e x)

/-- Analyze the Fourier coordinates of a physical amplitude with the inverse tensor transform. -/
def down (e : J ≃ I × C) (L : Matrix C C ℂ) (r : ℕ) (w : Signals J r) :
    Columns I C r :=
  fun z y => (tensor r L).mulVec (fun c => w (pack e r (y,c))) z

/-- Linear equivalence between mode-by-mode seed amplitudes and physical amplitudes. -/
@[expose] def changeBasis (e : J ≃ I × C) (E L : Matrix C C ℂ)
    (left : L * E = 1) (right : E * L = 1) (r : ℕ) :
    Columns I C r ≃ₗ[ℂ] Signals J r where
  toFun := up e E r
  invFun := down e L r
  left_inv v := by
    funext z y
    unfold down up
    simp only [seed_pack, clock_pack]
    change ((tensor r L).mulVec ((tensor r E).mulVec (fun t => v t y))) z = v z y
    rw [Matrix.mulVec_mulVec, ← map_mul (tensor r), left, map_one, Matrix.one_mulVec]
  right_inv w := by
    funext x
    unfold up down
    change ((tensor r E).mulVec ((tensor r L).mulVec
      (fun c => w (pack e r (seedPart e x,c))))) (clockPart e x) = w x
    rw [Matrix.mulVec_mulVec, ← map_mul (tensor r), right, map_one, Matrix.one_mulVec, pack_both]
  map_add' v w := by
    funext x
    exact congrFun (Matrix.mulVec_add (tensor r E)
      (fun z => v z (seedPart e x)) (fun z => w z (seedPart e x))) (clockPart e x)
  map_smul' a v := by
    funext x
    exact congrFun (Matrix.mulVec_smul (tensor r E) a
      (fun z => v z (seedPart e x))) (clockPart e x)

end BHP9.Clock.ProductFrame
end
