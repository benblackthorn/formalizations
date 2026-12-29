module

public import Order25SpectrumPacket

public section

/- Fifth-power identity forces both the ordered slot and its signed charge. Fix
   the positive key increment 1 to read the midpoint system. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open General (Rays State drive Closed close_five letter)
open Spectral (Grid Mat)
open LegendrePairs.Order25.Lines (tone tone_zero tone_add tone_inj)

variable {P : Rays} {T : PhaseTable}

theorem five_rows (Q N : Mat) : Q^5*N=Q*(Q*(Q*(Q*(Q*N)))) := by
  have five (x : Mat) : x^5=x*(x*(x*(x*x))) := by
    exact (show x^((((1+1)+1)+1)+1) = _ by
      rw [pow_succ',pow_succ',pow_succ',pow_succ',pow_one])
  rw [five]
  simp only [mul_assoc]

theorem lap (e : routed P T ^ 5 = 1)
    (a b c d f g : Grid)
    (ab : along P a=b) (bc : along P b=c) (cd : along P c=d)
    (df : along P d=f) (fg : along P f=g) :
    g = a ∧ charge P T a + charge P T b + charge P T c +
      charge P T d + charge P T f = 0 := by
  let cost := charge P T a + charge P T b + charge P T c + charge P T d + charge P T f
  have read (N : Mat) : N a a = tone cost * N g a := by
    calc
      _ = (routed P T ^ 5 * N) a a := by rw [e,one_mul]
      _ = _ := by
        rw [five_rows,advance_at,ab,advance_at,bc,advance_at,cd,advance_at,df,advance_at,fg]
        simp only [cost,tone_add,mul_assoc]
  have unit : tone cost = 1 := by
    have h : (1:ℂ) = tone cost * 1 := read (Matrix.of fun _ _ => 1)
    exact (mul_one _).symm.trans h.symm
  have close : g=a := by
    by_contra ne
    have h : (if a=a then (1:ℂ) else 0) =
        tone cost * (if g=a then (1:ℂ) else 0) :=
      read (Matrix.of fun i _ => if i=a then 1 else 0)
    simp [ne] at h
  exact ⟨close,tone_inj (unit.trans tone_zero.symm)⟩

/-- The nonzero unit increment used to follow the five fibres in order. -/
@[expose]
def unitStep : NZ := ⟨1,by decide⟩

/-- Place a mixed state in fibre k with first frequency equal to one. -/
def here (k : F) (u : State) : Grid := ((u.1,k),(1,u.2.val))

theorem go (P : Rays) (i j : F) (d : i+1=j) (u : State) :
    along P (here i u) = here j (drive P unitStep (i*unitStep.val) u) := by
  have shift : i*unitStep.val=i := mul_one i
  rw [shift,← d]
  exact General.next_key_packet P unitStep i u

theorem every_start (e : routed P T ^ 5 = 1) (a : State) : Closed P unitStep a := by
  let h := unitStep
  let b := drive P h (0*h.val) a
  let c := drive P h (1*h.val) b
  let d := drive P h (2*h.val) c
  let f := drive P h (3*h.val) d
  let g := drive P h (4*h.val) f
  have ret : here 0 g = here 0 a :=
    (lap e (here 0 a) (here 1 b) (here 2 c) (here 3 d) (here 4 f) (here 0 g)
      (go P 0 1 (by decide) a) (go P 1 2 (by decide) b)
      (go P 2 3 (by decide) c) (go P 3 4 (by decide) d)
      (go P 4 0 (by decide) f)).1
  have back : a=g := Prod.ext (congrArg (fun i : Grid => i.1.1) ret.symm)
    (Subtype.ext (congrArg (fun i : Grid => i.2.2) ret.symm))
  exact close_five a b c d f rfl rfl rfl rfl back

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
