module

public import BHT10MixedFibre
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! Original signed chirps. The only inputs to post_center are the two
constant same-sheet coefficient systems and the mixed centre coefficient.
No mean, profile, rank or selected tangent receiver is assumed. -/
namespace BHT10.OrderTen.FiveCycle
local notation "Key" => (ZMod 5)
/-- One five-by-five rational block of the order-ten signed chirp. -/
abbrev Panel := Key → Key → ℚ

/-- Extract the block specified by the two outer bits of a velocity matrix. -/
@[expose] def panel (X : Velocity) (s t : Bool) : Panel := fun a b => X (s,a) (t,b)

/-- Sum two row differences at columns matched by their affine exponent relation. -/
@[expose] def packet (U V : Panel) (r l a c b : Key) : ℚ :=
  U a b - U c b + V a (r*(b+l*(a+c))) - V c (r*(b+l*(a+c)))

/-- The matched sum of differences is constant in the column for every pair of rows. -/
@[expose] def Flat (U V : Panel) (r l : Key) : Prop :=
  ∀ a c b, packet U V r l a c b = packet U V r l a c 0

/-- The same exponent at the two panel columns. Use (u,v,r,l) =
    (1,3,2,1) above, (2,4,3,3) below. Both panel sign products are +. -/
theorem match_phase (u v r l : Key) (h : v*r = u) (g : v*(1-2*r*l) = u)
    (a c b : Key) :
    u*((b-a)^2-(b-c)^2) =
      v*((r*(b+l*(a+c))-a)^2-(r*(b+l*(a+c))-c)^2) := by
  calc
    _ = v*(1-2*r*l)*(a^2-c^2) + 2*(v*r)*b*(c-a) := by rw [h,g]; ring
    _ = _ := by ring

/-- Average of a rational profile over the five residue classes. -/
private def avg (f : Key → ℚ) : ℚ := (∑ i, f i) / 5

private theorem avg_add (f g : Key → ℚ) :
    avg (fun i => f i + g i) = avg f + avg g := by
  unfold avg
  rw [Finset.sum_add_distrib]
  ring

private theorem avg_sub (f g : Key → ℚ) :
    avg (fun i => f i - g i) = avg f - avg g := by
  unfold avg
  rw [Finset.sum_sub_distrib]
  ring

private theorem avg_const (x : ℚ) : avg (fun _ => x) = x := by
  unfold avg
  rw [Finset.sum_const, show (Finset.univ : Finset Key).card = 5 by decide, nsmul_eq_mul]
  norm_num

private theorem avg_affine (f : Key → ℚ) (u v d : Key) (h : u*v = 1) :
    avg (fun x => f (u*x+d)) = avg f := by
  let e : Key ≃ Key :=
    { toFun := fun x => u*x+d
      invFun := fun y => v*(y-d)
      left_inv := fun x => by
        change v*(u*x+d-d) = x
        rw [add_sub_cancel_right, ← mul_assoc, mul_comm v u, h, one_mul]
      right_inv := fun y => by
        change u*(v*(y-d))+d = y
        rw [← mul_assoc, h, one_mul, sub_add_cancel] }
  unfold avg
  rw [show (∑ x : Key, f (u*x+d)) = ∑ x, f x from Equiv.sum_comp e f]

private theorem sheet (U V : Panel) (r v l w : Key)
    (hr : r*v = 1) (hk : r*l*w = 1) (h : Flat U V r l) :
    ∃ A B P Q L : Key → ℚ, (∑ x, L x) = 0 ∧
      (∀ a b, U a b = A a + P b + L (b+l*a)) ∧
      (∀ a b, V a b = B a + Q b + L (v*b-l*a)) := by
  let D : Panel := fun a c => packet U V r l a c 0
  let P := fun b => avg (fun c => U c b)
  let G : Panel := fun x c => V c (r*(x+l*c))
  let T := fun x => avg (G x)
  let L := fun x => T x - avg T
  let A := fun a => avg (D a) - avg (V a) + avg T
  let B := fun a => D a 0 - A a + A 0
  let Q := fun b => V 0 b - L (v*b)
  have hu (a b : Key) : U a b = A a + P b + L (b+l*a) := by
    have e : avg (fun c => U a b - U c b + V a (r*l*c+r*(b+l*a)) -
        G (b+l*a) c) = avg (D a) := by
      apply congrArg avg
      funext c
      dsimp only [G, D]
      rw [show r*l*c+r*(b+l*a) = r*(b+l*(a+c)) by ring,
        show r*(b+l*a+l*c) = r*(b+l*(a+c)) by ring]
      exact h a c b
    rw [avg_sub, avg_add, avg_sub, avg_const, avg_affine (V a) (r*l) w _ hk] at e
    change U a b - P b + avg (V a) - T (b+l*a) = avg (D a) at e
    dsimp only [A,L]
    linarith only [e]
  refine ⟨A,B,P,Q,L,?_,hu,?_⟩
  · dsimp only [L]
    rw [Finset.sum_sub_distrib, Finset.sum_const,
      show (Finset.univ : Finset Key).card = 5 by decide, nsmul_eq_mul]
    unfold avg
    norm_num; ring
  · intro a b
    have e := h a 0 (v*b-l*a)
    change U a (v*b-l*a) - U 0 (v*b-l*a) + V a (r*(v*b-l*a+l*(a+0))) -
      V 0 (r*(v*b-l*a+l*(a+0))) = D a 0 at e
    rw [add_zero, sub_add_cancel, ← mul_assoc, hr, one_mul, hu, hu,
      sub_add_cancel, mul_zero, add_zero] at e
    dsimp only [B,Q]
    linarith only [e]

private theorem independent (U V P Q : Key → ℚ)
    (h : ∀ a c, U a - V c + P (2*c-a) - Q (2*a-c) = 0) :
    ∀ a c b y, U a - V c + P b - Q y = 0 := by
  have ha (a) : U a - avg V + avg P - avg Q = 0 := by
    have e : avg (fun c => U a - V c + P (2*c+(-a)) - Q ((-1)*c+2*a)) =
        avg (fun _ => 0) := by
      apply congrArg avg
      funext c
      rw [show (-1)*c+2*a = 2*a-c by ring, show 2*c+(-a) = 2*c-a by ring]
      exact h a c
    rw [avg_sub, avg_add, avg_sub, avg_const, avg_affine P 2 3 _ (by decide),
      avg_affine Q (-1) (-1) _ (by decide), avg_const] at e
    exact e
  have hc (c) : avg U - V c + avg P - avg Q = 0 := by
    have e : avg (fun a => U a - V c + P ((-1)*a+2*c) - Q (2*a+(-c))) =
        avg (fun _ => 0) := by
      apply congrArg avg
      funext a
      rw [show (-1)*a+2*c = 2*c-a by ring, show 2*a+(-c) = 2*a-c by ring]
      exact h a c
    rw [avg_sub, avg_add, avg_sub, avg_const, avg_affine P (-1) (-1) _ (by decide),
      avg_affine Q 2 3 _ (by decide), avg_const] at e
    exact e
  intro a c b y
  have inv : ∀ x z : Key, 2*(4*x+2*z)-(2*x+4*z) = x ∧
      2*(2*x+4*z)-(4*x+2*z) = z := by decide
  have e := h (2*b+4*y) (4*b+2*y)
  rw [(inv b y).1, (inv b y).2] at e
  linarith only [e, ha a, ha (2*b+4*y), hc c, hc (4*b+2*y)]

private theorem central (f : Key → ℚ) (d m : Key) :
    (∑ b : Key, if d-(b-m)^2 = d then f b else 0) = f m := by
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
  · rw [ite_eq_left (show d-(m-m)^2 = d by ring)]
  · intro b _ hb
    have hn : d-(b-m)^2 ≠ d := by
      intro h
      apply hb
      apply (show ∀ x y : Key, (x-y)^2 = 0 → x = y by decide) b m
      calc
        (b-m)^2 = d-(d-(b-m)^2) := by ring
        _ = 0 := by rw [h, sub_self]
    rw [ite_eq_right hn]

theorem center_read (X : Velocity) (a c : Key) :
    signedCoeff X a c (2*(a-c)^2) =
      rowDelta X a c true (2*a-c) - rowDelta X a c false (2*c-a) := by
  unfold signedCoeff
  simp only [right_phase, left_phase]
  rw [central (rowDelta X a c true) (2*(a-c)^2) (2*a-c),
    central (rowDelta X a c false) (2*(a-c)^2) (2*c-a)]

theorem post_center (X : Velocity)
    (ht : Flat (panel X false false) (panel X false true) 2 1)
    (hb : Flat (panel X true false) (panel X true true) 3 3)
    (hm : ∀ a c, signedCoeff X a c (2*(a-c)^2) = 0) :
    ∃ R C : Bool → Key → ℚ, ∃ L₀ L₁ : Key → ℚ, Split X R C L₀ L₁ ∧
      (∑ i, L₀ i) = 0 ∧ (∑ i, L₁ i) = 0 := by
  obtain ⟨A,B,P,Q,L₀,h₀,tl,tr⟩ := sheet _ _ 2 3 1 3 (by decide) (by decide) ht
  obtain ⟨E,F,W,Y,L₁,h₁,bl,br⟩ := sheet _ _ 3 2 3 4 (by decide) (by decide) hb
  have sep : ∀ a c b y, A a - B a - (E c - F c) + (P b - W b) - (Q y - Y y) = 0 := by
    apply independent (fun a => A a-B a) (fun c => E c-F c)
      (fun b => P b-W b) (fun y => Q y-Y y)
    intro a c
    have e := hm a c
    rw [center_read] at e
    change panel X false true a (2*a-c) - panel X true true c (2*a-c) -
      (panel X false false a (2*c-a) - panel X true false c (2*c-a)) = 0 at e
    have ctr : ∀ i j : Key, 3*(2*i-j)-1*i = 2*j ∧ 2*(2*i-j)-3*j = -i ∧
        (2*j-i)+1*i = 2*j ∧ (2*j-i)+3*j = -i := by decide
    obtain ⟨f,g,k,n⟩ := ctr a c
    rw [tr, br, tl, bl, f, g, k, n] at e
    linarith only [e]
  let R := fun (s : Bool) (a : Key) => if s then E a + W 0 - P 0 else A a
  let C := fun (t : Bool) (b : Key) => if t then B 0 + Q b - A 0 else P b
  refine ⟨R,C,L₀,L₁,?_,h₀,h₁⟩
  constructor
  · intro a b
    change panel X false false a b = A a + P b + L₀ (b+a)
    simpa only [one_mul] using tl a b
  · intro a b
    change panel X false true a b = A a + (B 0 + Q b - A 0) + L₀ (3*b-a)
    have e := tr a b
    rw [one_mul] at e
    linarith only [e, sep a 0 0 b, sep 0 0 0 b]
  · intro c b
    change panel X true false c b = E c + W 0 - P 0 + P b + L₁ (b+3*c)
    rw [bl]
    linarith only [sep 0 c b 0, sep 0 c 0 0]
  · intro c b
    change panel X true true c b = E c + W 0 - P 0 + (B 0 + Q b - A 0) + L₁ (2*b-3*c)
    rw [br]
    linarith only [sep 0 c 0 b]

end BHT10.OrderTen.FiveCycle
