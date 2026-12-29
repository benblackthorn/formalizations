module

public import Order25GapPairBasicRoots
import Mathlib.LinearAlgebra.Dimension.Constructions

public section

/- At the physical threshold every one of the 80 mixed five-cycles must have
   gain one. The 65 pure slots are shared. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.General.UniformCase

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Sample the mixed mode at fibre zero with frequencies h and ch. -/
def readAt (x : Modes) (t : Tag) : ℂ :=
  x (t.1,0) (t.2.2.val,t.2.1.val*t.2.2.val)

/-- Read the unmixed values and one mixed mode at each selected line label. -/
def sample (T : PhaseTable) {I : Type} (f : I → Tag) :
    ↥(Rayspace basic T) →ₗ[ℂ] ((Pure → ℂ) × (I → ℂ)) where
  toFun x := (pureRead x.val,fun i => readAt x.val (f i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem complete {T : PhaseTable} {I : Type} (f : I → Tag) (cov : Covers (moments T) f) :
    Function.Injective (sample T f) := by
  have zero (x : ↥(Rayspace basic T)) (e : sample T f x=0) : x=0 := by
    have path := (paths_iff _ _ _).mp x.property
    apply Subtype.ext
    apply vanishes path (congrArg Prod.fst e)
    rintro h ⟨a,r⟩
    let c : NZ := ⟨r.val/h.val,div_ne_zero r.property h.property⟩
    have ratio : c.val*h.val=r.val := div_mul_cancel₀ _ h.property
    change x.val (a,0) (h.val,r.val) = 0
    rw [← ratio]
    by_contra nz
    have cost := paid path _ _ nz
    rw [exact_bill] at cost
    have act : live (moments T) (a,c,h) :=
      (mul_eq_zero.mp cost).resolve_left
        (mul_ne_zero (by decide) (pow_ne_zero _ (mul_ne_zero c.property h.property)))
    obtain ⟨i,eq⟩ := cov a c h act
    have test : readAt x.val (f i)=0 := congrFun (congrArg Prod.snd e) i
    rw [eq] at test
    exact nz test
  intro x y h
  exact sub_eq_zero.mp (zero (x-y) (by rw [map_sub,h,sub_self]))

theorem excluded {T : PhaseTable} (hi : 48 ≤ signed phase (letter basic T))
    {I : Type} [Fintype I] (few : Fintype.card I ≤ 40) (f : I → Tag)
    (cov : Covers (moments T) f) : False := by
  have up := Strips.linear_bound (sample T f) (complete f cov)
  rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,pure_size] at up
  have lo := high_real hi
  omega

theorem saturated {T : PhaseTable} (hi : 48 ≤ signed phase (letter basic T)) (s c h : F) :
    poly (moments T) s c h=0 := by
  let m := moments T
  have double : Fintype.card Double ≤ 40 := by decide
  have narrow : Fintype.card Narrow ≤ 40 := by
    simp only [Narrow,Fintype.card_prod,Fintype.card_sum,nz_size,F,ZMod.card]; decide
  have z : m.total=0 := by
    by_contra n
    obtain ⟨f,cov⟩ := total_cover m n
    exact excluded hi double f cov
  have z' : m.horiz=0 ∧ m.skew=0 := by
    by_contra n
    have nz : m.horiz ≠ 0 ∨ m.skew ≠ 0 := by
      by_cases e : m.horiz=0
      · exact Or.inr fun d => n ⟨e,d⟩
      · exact Or.inl e
    obtain ⟨f,cov⟩ := linear_cover m z nz
    exact excluded hi narrow f cov
  have z'' : m.axis=0 ∧ m.vert=0 ∧ m.bias=0 := by
    by_contra n
    have nz : m.axis ≠ 0 ∨ m.vert ≠ 0 ∨ m.bias ≠ 0 := by
      by_cases e : m.axis=0
      · by_cases d : m.vert=0
        · exact Or.inr (Or.inr fun t => n ⟨e,d,t⟩)
        · exact Or.inr (Or.inl d)
      · exact Or.inl e
    obtain ⟨f,cov⟩ := const_cover m z z'.1 z'.2 nz
    exact excluded hi double f cov
  change poly m s c h=0
  simp [poly,z,z'.1,z'.2,z''.1,z''.2.1,z''.2.2]

theorem all_bills {T : PhaseTable} (hi : 48 ≤ signed phase (letter basic T))
    (a p : Axis) : bill T a p = 0 := by
  rcases a with ⟨s,k⟩
  rcases p with ⟨p,r⟩
  by_cases hp : p=0
  · subst p
    simp [bill,leg,toll,pt]
  · let h : NZ := ⟨p,hp⟩
    let c := r/p
    let i := k/p
    let b := s-i*r
    have pos : pt (b,0) (p,r) i=(s,k) := by
      change (s-i*r+i*r,0+k/p*p)=(s,k)
      rw [sub_add_cancel,zero_add,div_mul_cancel₀ _ hp]
    rw [← pos,invariant]
    have e := exact_bill T b c h
    rw [saturated hi,mul_zero] at e
    rw [show (p,r)=(h.val,c*h.val) from Prod.ext rfl (div_mul_cancel₀ r hp).symm]
    exact e


end LegendrePairs.Order25.FifthCensus.GapPair.Projected.General.UniformCase
end
