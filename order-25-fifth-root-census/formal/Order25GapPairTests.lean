module

public import Order25GapPairPure
import Mathlib.Algebra.Field.ZMod

public section

/- For nonzero slope c the two triangle tests on the witness leave only (t,c) = (1,4). -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair

open LegendrePairs.Order25.Lines (tone tone_add tone_inj tone_zero)
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The point in fibre k on the line with intercept t and slope c. -/
@[expose]
def run (t c k : F) : Axis := (t + k*c,k)

theorem run_freq (t c k l u p : F) (hk : k ≠ 4) (hl : l ≠ 4) (step : u*(l-k)=p) :
    outFreq u (run t c k) (run t c l) = (p,p*c) ∧
    inFreq u (run t c k) (run t c l) = (p,p*c) := by
  have sec : u*(t+l*c-(t+k*c))=p*c := by rw [← step]; ring
  have away (i : F) (hi : i ≠ 4) (x : F) : port i x = x := by
    unfold port
    exact ite_eq_right hi
  simp only [outFreq,inFreq,run,away _ hk,away _ hl,step,sec,true_and]

theorem run_edge {x : Modes} {u : F} (h : Edges true u x)
    (t c k l p : F) (hk : k ≠ 4) (hl : l ≠ 4) (step : u*(l-k)=p) :
    x (run t c k) (p,p*c) =
    tone (-(u*cost (run t c k) (run t c l))) * x (run t c l) (p,p*c) := by
  have e := h (run t c k) (run t c l)
  obtain ⟨e₀,e₁⟩ := run_freq t c k l u p hk hl step
  rw [e₀,e₁,show tilt true = 1 by rfl,mul_one] at e
  exact e

/-- The negative sum of rectangle costs around fibres 0, 1 and j with weights 1, v and w. -/
def tri (t c j v w : F) : F :=
  -cost (run t c 0) (run t c 1) - v*cost (run t c 1) (run t c j)
    - w*cost (run t c j) (run t c 0)

theorem first_charge : ∀ t c : F, tri t c 2 1 2 = 3*(t+c)*c^2 := by decide

theorem second_charge : ∀ t c : F, tri t c 3 3 3 = -(t+2+3*c)*c^2 := by decide

theorem last_line : ∀ t c : F, c ≠ 0 → 3*(t+c)*c^2=0 →
    -(t+2+3*c)*c^2=0 → t=1 ∧ c=4 := by decide

theorem loop_charge {x : Modes} (h : x ∈ allClocks true)
    (t c p : F) (hp : p ≠ 0) (hn : x (run t c 0) (p,p*c) ≠ 0)
    (j v w : F) (hj : j ≠ 4) (hv : v ≠ 0) (hw : w ≠ 0)
    (sv : v*(j-1)=1) (sw : w*(0-j)=1) : tri t c j v w = 0 := by
  have all := (every_edges true x).mp h
  have leg₀ := run_edge (all p hp) t c 0 1 p (by decide) (by decide) (by ring)
  have leg₁ := run_edge (all (p*v) (mul_ne_zero hp hv)) t c 1 j p
    (by decide) hj (by rw [mul_assoc,sv,mul_one])
  have leg₂ := run_edge (all (p*w) (mul_ne_zero hp hw)) t c j 0 p
    hj (by decide) (by rw [mul_assoc,sw,mul_one])
  have charge :
      -(p*cost (run t c 0) (run t c 1)) +
      -(p*v*cost (run t c 1) (run t c j)) +
      -(p*w*cost (run t c j) (run t c 0)) = p*tri t c j v w := by
    unfold tri
    ring
  have cycle : x (run t c 0) (p,p*c) =
      tone (p*tri t c j v w) * x (run t c 0) (p,p*c) := by
    calc
      _ = tone (-(p*cost (run t c 0) (run t c 1))) * x (run t c 1) (p,p*c) := leg₀
      _ = _ := by
        rw [leg₁,leg₂,← mul_assoc,← mul_assoc,← tone_add,← tone_add,charge]
  have e : tone (p*tri t c j v w) = tone 0 := by
    apply mul_right_cancel₀ hn
    exact cycle.symm.trans (by rw [tone_zero,one_mul])
  exact (mul_eq_zero.mp (tone_inj e)).resolve_left hp

theorem surviving {x : Modes} (h : x ∈ allClocks true)
    (t c p : F) (hp : p ≠ 0) (hc : c ≠ 0)
    (hn : x (run t c 0) (p,p*c) ≠ 0) : t=1 ∧ c=4 := by
  have one := loop_charge h t c p hp hn 2 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have two := loop_charge h t c p hp hn 3 3 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [first_charge] at one
  rw [second_charge] at two
  exact last_line t c hc one two

end LegendrePairs.Order25.FifthCensus.GapPair
end
