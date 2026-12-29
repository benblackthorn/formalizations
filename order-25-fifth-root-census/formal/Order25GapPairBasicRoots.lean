module

public import Order25GapPairBasicMoment

public section

/- A nonzero polynomial of degree at most two has at most two nonzero roots. At degree at most
one the bound drops to one. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.General.UniformCase

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

theorem quadratic {a b c : F} (n : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ g : Bool → NZ, ∀ u : NZ, a*u.val^2+b*u.val+c=0 → ∃ i, g i=u := by
  classical
  let root := fun u : NZ => a*u.val^2+b*u.val+c=0
  have pair (x y : NZ) (rx : root x) (ry : root y) (e : x ≠ y) :
      a*(x.val+y.val)+b=0 := by
    have f : (x.val-y.val)*(a*(x.val+y.val)+b)=0 := by
      calc
        _ = (a*x.val^2+b*x.val+c)-(a*y.val^2+b*y.val+c) := by ring
        _ = 0 := by rw [show a*x.val^2+b*x.val+c=0 from rx,
          show a*y.val^2+b*y.val+c=0 from ry,sub_self]
    exact (mul_eq_zero.mp f).resolve_left
      (sub_ne_zero.mpr (fun t => e (Subtype.ext t)))
  by_cases one : ∃ u, root u
  · obtain ⟨x,rx⟩ := one
    by_cases two : ∃ y, root y ∧ x ≠ y
    · obtain ⟨y,ry,ne⟩ := two
      have p := pair x y rx ry ne
      have nz : a ≠ 0 := by
        intro az
        have bz : b=0 := by simpa only [az,zero_mul,zero_add] using p
        have cz : c=0 := by
          change a*x.val^2+b*x.val+c=0 at rx
          simpa only [az,bz,zero_mul,zero_add] using rx
        exact ((n.resolve_left (not_not.mpr az)).resolve_left (not_not.mpr bz)) cz
      refine ⟨fun j => if j then x else y,?_⟩
      intro u ru
      by_cases e : x=u
      · exact ⟨true,e⟩
      · have eq := add_right_cancel (p.trans (pair x u rx ru e).symm)
        exact ⟨false,Subtype.ext (add_left_cancel (mul_left_cancel₀ nz eq))⟩
    · refine ⟨fun _ => x,?_⟩
      intro u ru
      by_cases e : x=u
      · exact ⟨true,e⟩
      exact (two ⟨u,ru,e⟩).elim
  · exact ⟨fun _ => ⟨1,one_ne_zero⟩,fun u ru => (one ⟨u,ru⟩).elim⟩

theorem exceptional {a b : F} (n : a ≠ 0 ∨ b ≠ 0) :
    ∃ c : NZ, ∀ x : NZ, a+b*x.val=0 → c=x := by
  by_cases hit : ∃ c : NZ, a+b*c.val=0
  · obtain ⟨c,e⟩ := hit
    have nz : b ≠ 0 := by
      intro z
      rw [z,zero_mul,add_zero] at e
      exact (n.resolve_right (not_not.mpr z)) e
    refine ⟨c,?_⟩
    intro x h
    exact Subtype.ext (mul_left_cancel₀ nz (add_left_cancel (e.trans h.symm)))
  · exact ⟨⟨1,one_ne_zero⟩,fun x e => (hit ⟨x,e⟩).elim⟩

/-- A mixed line label gives its intercept, nonzero slope and nonzero step. -/
abbrev Tag := F × NZ × NZ

/-- The moment polynomial vanishes at the specified line label. -/
@[expose]
def live (m : Charges) (t : Tag) : Prop := poly m t.1 t.2.1.val t.2.2.val=0

/-- The index map reaches every mixed label where the moment polynomial vanishes. -/
@[expose]
def Covers {I : Type} (m : Charges) (read : I → Tag) : Prop :=
  ∀ a (c h : NZ), live m (a,c,h) → ∃ i, read i=(a,c,h)

/-- Two possible roots for each intercept and choice of nonzero slope or step. -/
abbrev Double := (F × NZ) × Bool
/-- For each step allow all intercepts at one exceptional slope and one candidate per slope. -/
abbrev Narrow := (F ⊕ NZ) × NZ

theorem total_cover (m : Charges) (nz : m.total ≠ 0) :
    ∃ f : Double → Tag, Covers m f := by
  classical
  have possible (s : F) (c : NZ) :
      ∃ g : Bool → NZ, ∀ h : NZ, live m (s,c,h) → ∃ i, g i=h := by
    let q := m.total*s^2+(m.horiz+m.skew*c.val)*s+m.axis*c.val^2+m.vert*c.val+m.bias
    obtain ⟨g,ok⟩ := quadratic (a := m.total*c.val^2) (b := 0) (c := q)
      (Or.inl (mul_ne_zero nz (pow_ne_zero _ c.property)))
    refine ⟨g,?_⟩
    intro h e
    apply ok
    change poly m s c.val h.val=0 at e
    exact (show m.total*c.val^2*h.val^2 + 0*h.val+q=poly m s c.val h.val by
      unfold q poly; ring).trans e
  let g := fun s c => Classical.choose (possible s c)
  refine ⟨fun i => (i.1.1,i.1.2,g i.1.1 i.1.2 i.2),?_⟩
  intro s c h active
  obtain ⟨i,e⟩ := Classical.choose_spec (possible s c) h active
  exact ⟨((s,c),i),congrArg (fun u => (s,c,u)) e⟩

theorem linear_cover (m : Charges) (z : m.total=0) (n : m.horiz ≠ 0 ∨ m.skew ≠ 0) :
    ∃ f : Narrow → Tag, Covers m f := by
  obtain ⟨j,key⟩ := exceptional n
  let u := fun c : NZ => -(m.axis*c.val^2+m.vert*c.val+m.bias)/(m.horiz+m.skew*c.val)
  let f : Narrow → Tag := fun i =>
    Sum.elim (fun a => (a,j,i.2)) (fun c => (u c,c,i.2)) i.1
  refine ⟨f,?_⟩
  intro a c h act
  by_cases eq : m.horiz + m.skew*c.val = 0
  · exact ⟨(.inl a,h),congrArg (fun i => (a,i,h)) (key c eq)⟩
  · have e : u c=a := by
      apply (div_eq_iff eq).mpr
      change poly m a c.val h.val=0 at act
      calc
        _ = a*(m.horiz+m.skew*c.val)-poly m a c.val h.val := by rw [poly,z]; ring
        _ = _ := by rw [act,sub_zero]
    exact ⟨(.inr c,h),congrArg (fun i => (i,c,h)) e⟩

theorem const_cover (m : Charges) (z : m.total=0) (x : m.horiz=0) (y : m.skew=0)
    (non : m.axis ≠ 0 ∨ m.vert ≠ 0 ∨ m.bias ≠ 0) :
    ∃ f : Double → Tag, Covers m f := by
  obtain ⟨g,ok⟩ := quadratic non
  refine ⟨fun i => (i.1.1,g i.2,i.1.2),?_⟩
  intro a c h e
  change poly m a c.val h.val=0 at e
  simp only [poly,z,x,y,zero_mul,zero_add] at e
  obtain ⟨i,eq⟩ := ok c e
  exact ⟨((a,h),i),congrArg (fun t => (a,t,h)) eq⟩

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.General.UniformCase
end
