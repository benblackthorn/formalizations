module

public import BHP8AxisReceive
public import BHP8Oblique


public section

/- The real coefficients act on the same ordered complex submodules.
   Test vectors from three real basis points already span every triple. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles

variable {K R W J X Y : Mat Cell}

/-- Multiply a fixed first-axis vector by the three components of a real point. -/
@[expose] def atom (v : block R) (x : Point) : Triple R :=
  ((x.1 : ℂ) • v,(x.2.1 : ℂ) • v,(x.2.2 : ℂ) • v)

theorem span (w : Triple R) :
    atom w.1 e + atom w.2.1 f + atom w.2.2 j = w := by
  rcases w with ⟨x,y,z⟩
  simp [atom,e,f,j]

theorem first_on_atom (c t : ℝ) (v : block R) (x : Point) :
    aboutFirst (c : ℂ) (t : ℂ) (atom v x) = atom v (A c t x) := by
  simp only [aboutFirst,A,turnA,atom,one_mul,mul_one,Complex.ofReal_add,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_pow,
    smul_smul,← add_smul,← sub_smul]

theorem second_on_atom (c t : ℝ) (v : block R) (x : Point) :
    aboutSecond (c : ℂ) (t : ℂ) (atom v x) = atom v (D c t x) := by
  simp only [aboutSecond,D,turnD,atom,one_mul,mul_one,Complex.ofReal_add,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_pow,
    smul_smul,← add_smul,← sub_smul]

/-- A rank-three axis and a block equivalence intertwining both actions on simple tensors. -/
@[expose] def Routed (K R X Y : Mat Cell) (c t : ℝ) : Prop :=
  Module.finrank ℂ (block R) = 3 ∧
  ∃ T : Triple R ≃ₗ[ℂ] block K, ∀ (v : block R) (x : Point),
    X.mulVec (T (atom v x)).val = (T (atom v (A c t x))).val ∧
    Y.mulVec (T (atom v x)).val = (T (atom v (D c t x))).val

theorem routed {c t : ℝ} (h : Chart K R W J X Y (c : ℂ) (t : ℂ)) :
    Routed K R X Y c t := by
  obtain ⟨_,n,T,_,_,both⟩ := h
  refine ⟨n,T,?_⟩
  intro v x
  simpa only [first_on_atom,second_on_atom] using both (atom v x)

theorem physical {L M R₂ W₂ J₂ : Mat Cell} (d : Input K L M R W J R₂ W₂ J₂) :
    Routed K R U V (-2/3) (-1/5) ∧ Routed L R₂ (-U) (-V) 0 (1/3) := by
  have h := receive d
  constructor
  · refine routed (W := W) (J := J) ?_
    rw [show ((-2/3 : ℝ) : ℂ) = -2/3 by norm_num,show ((-1/5 : ℝ) : ℂ) = -1/5 by norm_num]
    exact h.2.2.1
  · refine routed (W := W₂) (J := J₂) ?_
    rw [Complex.ofReal_zero,show ((1/3 : ℝ) : ℂ) = 1/3 by norm_num]
    exact h.2.2.2.1

end Butson.EightMoment.Rotation.Circles
