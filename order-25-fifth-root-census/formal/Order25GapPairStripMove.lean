module

public import Order25GapPairPlacement
public import Order25GapPairEight
import Order25LinesEntries

public section

/- The ordinary move is on the literal labelled cells, not on a
   quotient of polynomials. The exceptional key is k=4, not k=0. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (tone tone_add tone_unit)

/-- Insert the three low-degree coefficients and set the other five to zero. -/
@[expose]
def lift3 (z : Params) : Eight :=
  ⟨z.1,z.2.1,0,z.2.2,0,0,0,0⟩

/-- Retain only the coefficients of u²v², u²v³ and u³v². -/
@[expose]
def keep3 (b : Eight) : Params := (b.c22,b.c23,b.c32)

/-- The centered polynomial u²v²(A + Bv + Cu) of the three-term family. -/
@[expose]
def small (z : Params) (u v : F) : F :=
  z.1*u^2*v^2 + z.2.1*u^2*v^3 + z.2.2*u^3*v^2

theorem lift_eq (z : Params) : normal (lift3 z) = small z := by
  funext u v
  simp only [normal,lift3,small]
  ring

/-- Evaluate the centered phase at the original row and fibre coordinates. -/
@[expose]
def place (d : Sheet) : PhaseTable := fun p => d (p.1-1) (p.2-4)
/-- The exceptional-profile exponent matrix with the centered phase d. -/
@[expose]
def matrix (d : Sheet) : EMatrix := chart (place d)
/-- Translate the phase table so that the exceptional fibre and its central row have label zero. -/
def centerTable (T : PhaseTable) : Sheet := fun u v => T (u+1,v+4)

theorem place_back (T : PhaseTable) : matrix (centerTable T) = chart T := by
  have e : place (centerTable T) = T := by
    funext p
    simp [place,centerTable]
  rw [matrix,e]

theorem shifted_slot (z : Params) : matrix (small z) = shifted z := rfl

theorem physical_ray : ∀ s k : F, specialLabel s k = 1 + ray (k-4) (s-1) := by decide

theorem strip_cells {d : Sheet} {b : Eight} (f g r t : F → F)
    (eqn : ∀ u v, d u v = normal b u v + f u + g v + v*r u + t v*ray v u)
    (i l : Axis) :
    matrix d i l =
      matrix (normal b) (slide (fun s => r (s-1)) i) (slide (fun k => t (k-4)) l) +
      (f (i.1-1)-4*r (i.1-1)) + (g (l.1-4)-t (l.1-4)) := by
  rcases i with ⟨s,z⟩
  rcases l with ⟨k,y⟩
  change z*k + specialLabel s k*y + d (s-1) (k-4) =
    ((z+r (s-1))*k + specialLabel s k*(y+t (k-4)) + normal b (s-1) (k-4)) +
    (f (s-1)-4*r (s-1)) + (g (k-4)-t (k-4))
  rw [physical_ray,eqn]
  ring

theorem strip_ordinary {d : Sheet} {b : Eight} (h : Stripped d b) :
    LegendrePairs.Order25.FifthCensus.ordinary
      (entries phase (matrix (normal b))) (entries phase (matrix d)) := by
  obtain ⟨f,g,r,t,eqn⟩ := h
  let R := slide (fun s => r (s-1))
  let S := slide (fun k => t (k-4))
  let a := fun i : Axis => f (i.1-1)-4*r (i.1-1)
  let c := fun l : Axis => g (l.1-4)-t (l.1-4)
  refine ⟨R,S,fun i => tone (a i),fun l => tone (c l),
    fun _ => tone_unit _,fun _ => tone_unit _,?_⟩
  intro i l
  change tone (matrix d i l) = tone (matrix (normal b) (R i) (S l)) * tone (a i) * tone (c l)
  rw [← tone_add,← tone_add]
  exact congrArg tone (strip_cells f g r t eqn i l)

theorem chart_normal (T : PhaseTable) :
    ∃! b, Stripped (centerTable T) b ∧
      LegendrePairs.Order25.FifthCensus.ordinary
        (entries phase (matrix (normal b))) (entries phase (chart T)) := by
  refine ⟨extract (centerTable T),⟨produces _,?_⟩,fun _ h => (recovers h.1).symm⟩
  rw [← place_back T]
  exact strip_ordinary (produces _)

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips
end
