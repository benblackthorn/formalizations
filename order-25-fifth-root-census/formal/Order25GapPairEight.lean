module

public import Order25GapPairInterpolate

public section

/- The exceptional fibre coefficient removes the term of bidegree (3,4). The remaining eight
coefficients determine the reduced phase. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The centered phase coefficients of bidegrees two through four except (3,4). -/
structure Eight where
  /-- The coefficient of u²v² in the centered phase. -/
  c22 : F
  /-- The coefficient of u²v³ in the centered phase. -/
  c23 : F
  /-- The coefficient of u²v⁴ in the centered phase. -/
  c24 : F
  /-- The coefficient of u³v² in the centered phase. -/
  c32 : F
  /-- The coefficient of u³v³ in the centered phase. -/
  c33 : F
  /-- The coefficient of u⁴v² in the centered phase. -/
  c42 : F
  /-- The coefficient of u⁴v³ in the centered phase. -/
  c43 : F
  /-- The coefficient of u⁴v⁴ in the centered phase. -/
  c44 : F

/-- Extract the eight interpolation coefficients left by the exceptional-profile gauge. -/
def extract (d : Sheet) : Eight :=
  ⟨coeffAt d 2 2,coeffAt d 2 3,coeffAt d 2 4,coeffAt d 3 2,
   coeffAt d 3 3,coeffAt d 4 2,coeffAt d 4 3,coeffAt d 4 4⟩

/-- Reconstruct the centered polynomial from its eight surviving monomial coefficients. -/
@[expose]
def normal (b : Eight) (u v : F) : F :=
  u^2*(b.c22*v^2+b.c23*v^3+b.c24*v^4) +
  u^3*(b.c32*v^2+b.c33*v^3) +
  u^4*(b.c42*v^2+b.c43*v^3+b.c44*v^4)

/-- The phase differs from the specified polynomial by row, column and two origin changes. -/
@[expose]
def Stripped (d : Sheet) (b : Eight) : Prop :=
  ∃ f g r t : F → F, ∀ u v, d u v =
    normal b u v + f u + g v + v*r u + t v*ray v u

theorem produces (d : Sheet) : Stripped d (extract d) := by
  let f := fun u : F => rowCoeff d 1 0*u + coeffAt d 2 0*u^2 +
    (coeffAt d 3 0+coeffAt d 3 4)*u^3 + coeffAt d 4 0*u^4
  let r := fun u : F => coeffAt d 2 1*u^2 + coeffAt d 3 1*u^3 + coeffAt d 4 1*u^4
  let t := fun v : F => rowCoeff d 1 v - rowCoeff d 1 0 - coeffAt d 3 4*(1-v^4)
  refine ⟨f,rowCoeff d 0,r,t,?_⟩
  intro u v
  have last : t v*ray v u = (rowCoeff d 1 v-rowCoeff d 1 0)*u -
      coeffAt d 3 4*(1-v^4)*u^3 := by
    by_cases h : v=0
    · subst v
      simp [t,ray]
    · rw [ray,ite_eq_right h]
      simp [t,fourth h]
  rw [expand_u d u v,expand_v d 2 v,expand_v d 3 v,expand_v d 4 v,last]
  simp only [normal,extract,f,r]
  ring

theorem recovers {d : Sheet} {b : Eight} (h : Stripped d b) : extract d = b := by
  obtain ⟨f,g,r,t,h⟩ := h
  have read (v : F) :
      rowCoeff d 2 v = pick f 2 + v*pick r 2 + b.c22*v^2 + b.c23*v^3 + b.c24*v^4 ∧
      rowCoeff d 3 v = pick f 3 + v*pick r 3 + b.c32*v^2 + b.c33*v^3 +
        (t 0-t 0*v^4) ∧
      rowCoeff d 4 v = pick f 4 + v*pick r 4 + b.c42*v^2 + b.c43*v^3 + b.c44*v^4 := by
    refine upper_three (fun u => d u v) (pick f 0+g v+v*pick r 0)
      (pick f 1+v*pick r 1+t v*v^4)
      (pick f 2 + v*pick r 2 + b.c22*v^2 + b.c23*v^3 + b.c24*v^4)
      (pick f 3 + v*pick r 3 + b.c32*v^2 + b.c33*v^3 + (t 0-t 0*v^4))
      (pick f 4 + v*pick r 4 + b.c42*v^2 + b.c43*v^3 + b.c44*v^4) ?_
    intro u
    rw [h,evaluate_five f u,evaluate_five r u,ray_split]
    unfold normal
    ring
  obtain ⟨e₂₂,e₂₃,e₂₄⟩ :=
    upper_three (rowCoeff d 2) (pick f 2) (pick r 2) b.c22 b.c23 b.c24 (by
      intro v
      rw [(read v).1]
      ring)
  obtain ⟨e₃₂,e₃₃,_⟩ :=
    upper_three (rowCoeff d 3) (pick f 3+t 0) (pick r 3) b.c32 b.c33 (-(t 0)) (by
      intro v
      rw [(read v).2.1]
      ring)
  obtain ⟨e₄₂,e₄₃,e₄₄⟩ :=
    upper_three (rowCoeff d 4) (pick f 4) (pick r 4) b.c42 b.c43 b.c44 (by
      intro v
      rw [(read v).2.2]
      ring)
  unfold extract coeffAt
  rw [e₂₂,e₂₃,e₂₄,e₃₂,e₃₃,e₄₂,e₄₃,e₄₄]

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips
end
