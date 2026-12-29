module

public import BHT11LevelsStatement
public import BHMainExceptionalSpaces
public import BHMainShareInfimum
public import BHMainPatternGerm
import BHMainExceptionalGauge
import BHMainExceptionalFourier

public section

noncomputable section

namespace BHMain.Physical
open BHT11Amplify (hadamard full rational)
open BHT11Levels (attainable exceptional)
open Exceptional (held)

/-- A complex square of variable positive finite order. -/
structure Square where
  /-- Common row and column index type. -/
  ι : Type
  /-- Enumeration of the indices for the finite row sums. -/
  finite : Fintype ι
  /-- Excludes the empty matrix from the range of orders. -/
  inhabited : Nonempty ι
  /-- Entries before imposing the Hadamard and level conditions. -/
  H : Matrix ι ι ℂ

/-- A square with a chosen row and column for dephasing. -/
structure Frame where
  /-- Underlying square before fixing the axes. -/
  M : Square
  /-- Row on which velocities must vanish. -/
  a : M.ι
  /-- Column on which velocities must vanish. -/
  b : M.ι

/-- Regard a square on a given finite nonempty index set as a variable-order example. -/
@[expose] def pack {I : Type} [Fintype I] [Nonempty I] (H : Matrix I I ℂ) : Square :=
  ⟨I, inferInstance, inferInstance, H⟩

/-- Fix a row and a column independently for the dephased ratio. -/
@[expose] def frame {I : Type} [Fintype I] [Nonempty I] (H : Matrix I I ℂ) (a b : I) : Frame :=
  ⟨pack H, a, b⟩

/-- The matrix is Hadamard and `k` is the least level attainable by rephasing. -/
@[expose] def exactLevel (k : ℕ) (M : Square) : Prop :=
  letI := M.finite
  hadamard M.H ∧ IsLeast (attainable M.H) k

/-- Full real defect used as the denominator of the two full shares. -/
@[expose] def E (M : Square) : ℝ :=
  letI := M.finite
  (full Complex.ofRealHom M.H : ℝ)

/-- Full dimension of the rational tangent, cast to a real number. -/
@[expose] def Q (M : Square) : ℝ :=
  letI := M.finite
  (rational M.H : ℝ)

/-- Dimension of the real span of straight velocities, cast to a real number. -/
@[expose] def V (M : Square) : ℝ :=
  letI := M.finite
  (Pattern.velocities M.H : ℝ)

/-- Real defect with the marked row and column fixed. -/
@[expose] def E' (F : Frame) : ℝ :=
  letI := F.M.finite
  (held Complex.ofRealHom F.M.H F.a F.b : ℝ)

/-- Rational defect with the marked row and column fixed. -/
@[expose] def Q' (F : Frame) : ℝ :=
  letI := F.M.finite
  (held (Rat.castHom ℂ) F.M.H F.a F.b : ℝ)

/-- Full rational shares over all orders at exact level `k`. -/
@[expose] def ordinary (k : ℕ) := Share.values (exactLevel k) Q E
/-- Dephased rational shares at exact level `k` with positive real denominator. -/
@[expose] def marked (k : ℕ) := Share.values (fun F : Frame => exactLevel k F.M) Q' E'
/-- Fractions of the full tangent spanned by straight velocities at exact level `k`. -/
@[expose] def straight (k : ℕ) := Share.values (exactLevel k) V E

theorem E_pos (M : Square) : 0 < E M := by
  let := M.finite
  let := M.inhabited
  change 0 < (full Complex.ofRealHom M.H : ℝ)
  exact Nat.cast_pos.mpr (Exceptional.full_pos Complex.ofRealHom M.H)

theorem physical_velocity {k : ℕ} {M : Square} (h : exactLevel k M) :
    0 ≤ V M / E M ∧ V M / E M ≤ Q M / E M := by
  let := M.finite
  have pos : 0 ≤ V M := Nat.cast_nonneg (Pattern.velocities M.H)
  exact ⟨div_nonneg pos (E_pos M).le, Pattern.relative h.1⟩

theorem marked_domain {k : ℕ} (hk : 1 < k) :
    ∃ F : Frame, exactLevel k F.M ∧ 0 < E' F := by
  let : NeZero k := ⟨by omega⟩
  obtain ⟨H,hh,_,least,_,pos⟩ := Exceptional.domains hk
  exact ⟨frame H (0,0) (0,0), ⟨hh,least⟩, Nat.cast_pos.mpr (pos (0,0) (0,0)).1⟩

theorem full_domain {k : ℕ} (hk : 0 < k) :
    ∃ M : Square, exactLevel k M ∧ 0 < E M := by
  by_cases h : k = 1
  · subst k
    obtain ⟨H,hh,least,pos⟩ := Exceptional.first_domain
    exact ⟨pack H, ⟨hh,least⟩, Nat.cast_pos.mpr pos⟩
  obtain ⟨F,hF,_⟩ := marked_domain (show 1 < k by omega)
  exact ⟨F.M, hF, E_pos _⟩

theorem no_mark_one : marked 1 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨F,valid,pos,_⟩
  let := F.M.finite
  have zero := Exceptional.empty_one valid.1 valid.2.1 Complex.ofRealHom F.a F.b
  change 0 < (held Complex.ofRealHom F.M.H F.a F.b : ℝ) at pos
  rw [zero, Nat.cast_zero] at pos
  exact lt_irrefl _ pos

theorem ordinary_one {k : ℕ} (hk : 0 < k) (small : exceptional k) :
    sInf (ordinary k) = 1 := by
  refine Share.inf_one (exactLevel k) Q E ?_ (full_domain hk)
  intro M h
  let := M.finite
  let := M.inhabited
  have e := (Exceptional.equal_at_attainable small h.1 h.2.1).1
  exact congrArg (fun n : ℕ => (n : ℝ)) e.symm

theorem marked_one {k : ℕ} (hk : 1 < k) (small : exceptional k) :
    sInf (marked k) = 1 := by
  refine Share.inf_one (fun F : Frame => exactLevel k F.M) Q' E' ?_ (marked_domain hk)
  intro F h
  let := F.M.finite
  let := F.M.inhabited
  have e := (Exceptional.equal_at_attainable small h.1 h.2.1).2 F.a F.b
  exact congrArg (fun n : ℕ => (n : ℝ)) e.symm

end BHMain.Physical
