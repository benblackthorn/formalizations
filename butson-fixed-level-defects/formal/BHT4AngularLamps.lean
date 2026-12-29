module

public import BHT4TorusCoordinates
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

public section

/- Explicit continuous characters, not arbitrary pointwise choices.
   The second sign bit reverses the frequency, including that of
   the third coordinate of each determinant-one triple. -/
namespace BHT4Block.Velocity

open BHT4Block.Torus BHP3CRT.Cubic.Quintic BHP3CRT.Cubic.Quintic.Phases
open BHP3CRT.Rotations BHP3Rect.Spectrum.Listed

noncomputable section

/-- Four angular speeds, grouped by the two root triples. -/
abbrev Angles := (ℝ × ℝ) × (ℝ × ℝ)

/-- One-parameter subgroup of the four circles with the prescribed speeds. -/
def arc (u : Angles) (t : ℝ) : Four :=
  ((Circle.exp (t*u.1.1), Circle.exp (t*u.1.2)),
   (Circle.exp (t*u.2.1), Circle.exp (t*u.2.2)))

theorem arc_onto (p : Four) : ∃ u, arc u 1 = p := by
  obtain ⟨a,ha⟩ := Circle.exp_surjective p.1.1
  obtain ⟨b,hb⟩ := Circle.exp_surjective p.1.2
  obtain ⟨c,hc⟩ := Circle.exp_surjective p.2.1
  obtain ⟨d,hd⟩ := Circle.exp_surjective p.2.2
  refine ⟨((a,b),(c,d)), ?_⟩
  simp only [arc, one_mul, ha, hb, hc, hd]

/-- First circle character from the first triple. -/
def x₁ : Coord := ⟨fun t => t.1.1,rfl,fun _ _ => rfl,continuous_fst.comp continuous_fst⟩
/-- Second circle character from the first triple. -/
def x₂ : Coord := ⟨fun t => t.1.2,rfl,fun _ _ => rfl,continuous_snd.comp continuous_fst⟩
/-- First circle character from the second triple. -/
def x₃ : Coord := ⟨fun t => t.2.1,rfl,fun _ _ => rfl,continuous_fst.comp continuous_snd⟩
/-- Second circle character from the second triple. -/
def x₄ : Coord := ⟨fun t => t.2.2,rfl,fun _ _ => rfl,continuous_snd.comp continuous_snd⟩

/-- Pointwise product of two multiplicative coordinates. -/
private def pair (f g : Coord) : Coord :=
  ⟨fun t => f.val t * g.val t, by rw [f.one,g.one,one_mul],
    by intro a b; rw [f.mul,g.mul]; ac_rfl, f.cont.mul g.cont⟩

/-- Pointwise reciprocal of a multiplicative coordinate. -/
private def rev (f : Coord) : Coord :=
  ⟨fun t => (f.val t)⁻¹, by rw [f.one,inv_one],
    by intro a b; rw [f.mul,mul_inv_rev,mul_comm], f.cont.inv⟩

/-- Complete two coordinates to a triple with product one. -/
private def tri (x y : Coord) : Fin 3 → Coord := ![x,y,rev (pair x y)]

/-- Select one of the two triples of multiplicative coordinates and read its indicated entry. -/
private def base (b : Bool) (j : Fin 3) : Coord :=
  if b then tri x₃ x₄ j else tri x₁ x₂ j

/-- Character read at a tenth-power spectral label, constant one at the fixed label. -/
def pick : Lamps → Coord
  | .inl _ => ⟨fun _ => 1,rfl,fun _ _ => (one_mul _).symm,continuous_const⟩
  | .inr ((b,c),j) => if c then rev (base b j) else base b j

/-- Complete the first two angular rates by requiring the third to make their sum zero. -/
private def rate (q : ℝ × ℝ) : Fin 3 → ℝ := ![q.1,q.2,-(q.1+q.2)]

/-- Angular speed at the chosen spectral label, negated for a reciprocal. -/
def speed (u : Angles) : Lamps → ℝ
  | .inl _ => 0
  | .inr ((b,c),j) =>
    let s := rate (if b then u.2 else u.1) j
    if c then -s else s

private theorem triple_arc (x y : Coord) (q : ℝ × ℝ) (p : Four) (t : ℝ)
    (hx : x.val p = Circle.exp (t*q.1)) (hy : y.val p = Circle.exp (t*q.2))
    (j : Fin 3) : (tri x y j).val p = Circle.exp (t * rate q j) := by
  fin_cases j
  · exact hx
  · exact hy
  · change (x.val p * y.val p)⁻¹ = Circle.exp (t * -(q.1+q.2))
    rw [hx,hy,mul_neg,mul_add,Circle.exp_neg,Circle.exp_add]

theorem pick_arc (u : Angles) (t : ℝ) (i : Lamps) :
    (pick i).val (arc u t) = Circle.exp (t * speed u i) := by
  rcases i with w|⟨⟨b,c⟩,j⟩
  · change (1 : Circle) = Circle.exp (t*0)
    rw [mul_zero,Circle.exp_zero]
  · have core : (base b j).val (arc u t) =
        Circle.exp (t * rate (if b then u.2 else u.1) j) := by
      cases b
      · exact triple_arc x₁ x₂ u.1 (arc u t) t rfl rfl j
      · exact triple_arc x₃ x₄ u.2 (arc u t) t rfl rfl j
    cases c
    · exact core
    · change ((base b j).val (arc u t))⁻¹ =
        Circle.exp (t * -(rate (if b then u.2 else u.1) j))
      rw [core,mul_neg,Circle.exp_neg]

private theorem tri_at {R : Label → ℂ} (x y : Coord) (q : Plane) (p : Four)
    (hx : x.val p = q.1) (hy : y.val p = q.2) (e : fill q = ten R)
    (j : Fin 3) : ((tri x y j).val p : ℂ) = (rowOf R j)^10 := by
  fin_cases j
  · change (x.val p : ℂ) = ten R .o
    rw [hx,← e]; rfl
  · change (y.val p : ℂ) = ten R .a
    rw [hy,← e]; rfl
  · change (↑((x.val p * y.val p)⁻¹ : Circle) : ℂ) = ten R .b
    rw [hx,hy,← e]; rfl

theorem pick_at {R S : Label → ℂ} {p : Four} (e : fill p.1 = ten R)
    (f : fill p.2 = ten S) (i : Lamps) : ((pick i).val p : ℂ) = lamp R S i := by
  rcases i with w|⟨⟨b,c⟩,j⟩
  · change (↑(1 : Circle) : ℂ) = (1 : ℂ)^10
    rw [Circle.coe_one,one_pow]
  · have core : ((base b j).val p : ℂ) =
        (if b then rowOf S j else rowOf R j)^10 := by
      cases b
      · exact tri_at x₁ x₂ p.1 p rfl rfl e j
      · exact tri_at x₃ x₄ p.2 p rfl rfl f j
    cases c
    · exact core
    · change (↑(((base b j).val p)⁻¹ : Circle) : ℂ) =
        ((if b then rowOf S j else rowOf R j)⁻¹)^10
      rw [Circle.coe_inv,core,inv_pow]

theorem pick_read (i : Lamps) (p : Four) :
    (pick i).val p = Sum.elim (fun _ : Unit => (1 : Circle)) (fun d : Dir =>
      let q := if d.1.1 then p.2 else p.1
      let a := ![q.1,q.2,(q.1*q.2)⁻¹] d.2
      if d.1.2 then a⁻¹ else a) i := by
  rcases i with w|⟨⟨b,c⟩,j⟩
  · rfl
  · cases b <;> cases c <;> fin_cases j <;> rfl

theorem speed_read (u : Angles) (i : Lamps) :
    speed u i = Sum.elim (fun _ : Unit => (0 : ℝ)) (fun d : Dir =>
      let q := if d.1.1 then u.2 else u.1
      let a := ![q.1,q.2,-(q.1+q.2)] d.2
      if d.1.2 then -a else a) i := by
  rcases i with w|⟨⟨b,c⟩,j⟩
  · rfl
  · cases b <;> cases c <;> fin_cases j <;> rfl

end
end BHT4Block.Velocity
