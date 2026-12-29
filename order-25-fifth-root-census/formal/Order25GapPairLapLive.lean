module

public import Order25GapPairLapForm
import Mathlib.Algebra.Field.ZMod

public section

/- A visible mode makes the ordered charge test necessary wherever
   its actual slope is nonzero in amplitude. No freeness assumption. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (tone tone_add tone_zero tone_inj)

/-- Evaluate a mode whose second frequency is the change of the permuted row under increment r. -/
@[expose]
def node (x : Modes) (s k p r : F) : ℂ := x (s,k) (p,port k (s+r)-port k s)
/-- Read the mode along the line starting at row s in the exceptional fibre. -/
def walk (x : Modes) (s r p n : F) : ℂ := node x (s+n*r) (4+n*p) p r

variable {d : Sheet} {x : Modes} (hx : Visible d 1 x)
include hx

theorem one_way (s k p r : F) :
    node x s k p r = tone (-(cross d (s,k) (s+r,k+p))) *
      x (s+r,k+p) (p,port (k+p) (s+r)-port (k+p) s) := by
  have h := hx (s,k) (s+r,k+p)
  simp only [outFreq,inFreq,one_mul,show k+p-k=p by ring] at h
  exact h

theorem onward (s r p n m : F) (hp : p ≠ 0) (e : n+1=m) (hm : m ≠ 0) :
    walk x s r p n = tone (-(leg d s r p n)) * walk x s r p m := by
  let u := s+n*r
  let k := 4+n*p
  have row : u+r=s+m*r := by unfold u; rw [← e]; ring
  have col : k+p=4+m*p := by unfold k; rw [← e]; ring
  have side : k+p ≠ 4 := by
    rw [col]
    intro eq
    exact mul_ne_zero hm hp (add_left_cancel (show (4:F)+m*p=4+0 by
      rw [add_zero]; exact eq))
  have same : port (k+p) (u+r)-port (k+p) u =
      port (k+p) (u+r+r)-port (k+p) (u+r) := by
    simp only [port,ite_eq_right side]
    ring
  have atNext : walk x s r p m = node x (u+r) (k+p) p r := by rw [row,col]; rfl
  rw [atNext]
  exact (one_way hx u k p r).trans (by rw [same]; rfl)

theorem back (s r p : F) :
    walk x s r p 4 = tone (-(leg d s r p 4)) * node x s 4 p (Gauge.spin s r) := by
  have key : (4:F)+4*p=4-p := by rw [show (4:F) = -1 by decide]; ring
  have row : s+4*r=s-r := by rw [show (4:F) = -1 by decide]; ring
  have h := one_way hx (s-r) (4-p) p r
  rw [sub_add_cancel,sub_add_cancel] at h
  have last : port 4 (s+Gauge.spin s r)-port 4 s=port 4 s-port 4 (s-r) := by
    unfold Gauge.spin
    rw [show s+(port 4 (2*port 4 s-port 4 (s-r))-s)=port 4 (2*port 4 s-port 4 (s-r))
      by ring,port_involution]
    ring
  unfold walk leg
  rw [key,row,sub_add_cancel,sub_add_cancel]
  exact h.trans (by unfold node; rw [last])

theorem five_steps (s r p : F) (hp : p ≠ 0) :
    node x s 4 p r = tone (-(lap d s r p)) * node x s 4 p (Gauge.spin s r) := by
  have start : node x s 4 p r = walk x s r p 0 := by simp [walk]
  let f := leg d s r p
  have sum : -f 0 + -f 1 + -f 2 + -f 3 + -f 4 = -(lap d s r p) := by
    rw [unfold_lap]
    change _ = -(f 0+f 1+f 2+f 3+f 4)
    ring
  calc
    _ = walk x s r p 0 := start
    _ = _ := by
      rw [onward hx s r p 0 1 hp (by decide) one_ne_zero,
        onward hx s r p 1 2 hp (by decide) (by decide),
        onward hx s r p 2 3 hp (by decide) (by decide),
        onward hx s r p 3 4 hp (by decide) (by decide),back hx,
        ← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,
        ← tone_add,← tone_add,← tone_add,← tone_add]
      exact congrArg (fun t : F => tone t * node x s 4 p (Gauge.spin s r)) sum

theorem live_bill (s r p : F) (hp : p ≠ 0) (live : node x s 4 p r ≠ 0) :
    lap d s r p + lap d s (Gauge.spin s r) p = 0 := by
  have e := five_steps hx s r p hp
  have f := five_steps hx s (Gauge.spin s r) p hp
  rw [(Gauge.spin_law s r).1] at f
  rw [f,← mul_assoc,← tone_add,
    show -(lap d s r p) + -(lap d s (Gauge.spin s r) p) =
      -(lap d s r p + lap d s (Gauge.spin s r) p) by ring] at e
  have zero : tone (-(lap d s r p + lap d s (Gauge.spin s r) p)) = tone 0 := by
    apply mul_right_cancel₀ live
    exact e.symm.trans (by rw [tone_zero,one_mul])
  exact neg_eq_zero.mp (tone_inj zero)

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips
end
