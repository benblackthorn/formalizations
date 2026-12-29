module

public import Order25GapPairGeneralDouble2
public import Order25GapPairGeneralCentre

public section

/- Two distinct row orders satisfying the midpoint rule for the same nonzero step force a
constant profile or a single exceptional cubic after relabelling. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.General

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- At each k either g or the function x ↦ (g(x) − k)³ preserves the midpoint at k. -/
@[expose]
def compatible (g : F → F) : Prop :=
  ∀ k, Mid g k ∨ Mid (fun x => (g x-k)^3) k

theorem no_second_cube {g : F → F} {b : F} (cube : Bent g b) (works : compatible g) :
    False := by
  obtain ⟨a,d,ha,h⟩ := cube
  -- Set x=k-b, e=d-b. The two possible letters at k test these
  -- two second differences. At least one index defeats both.
  have miss : ∀ a e : F, a ≠ 0 → ∃ x : F,
      a*(x+1)^3+a*(x-1)^3 ≠ 2*(a*x^3) ∧
      (a*(x+1)^3+e-x)^3+(a*(x-1)^3+e-x)^3 ≠ 2*(a*x^3+e-x)^3 := by decide
  obtain ⟨x,bad,wrong⟩ := miss a (d-b) ha
  rcases works (x+b) with e|e
  · apply bad
    unfold Mid at e
    rw [h,h,h,show x+b+1-b=x+1 by ring,show x+b-1-b=x-1 by ring,add_sub_cancel_right] at e
    suffices a*(x+1)^3+a*(x-1)^3+2*d = 2*(a*x^3)+2*d by exact add_right_cancel this
    calc
      _ = a*(x+1)^3+d+(a*(x-1)^3+d) := by ring
      _ = _ := by rw [e]; ring
  · have eq (y : F) : g (y+b)-(x+b) = a*y^3+(d-b)-x := by rw [h,add_sub_cancel_right]; ring
    apply wrong
    dsimp only [Mid] at e
    rw [show x+b+1=x+1+b by ring,show x+b-1=x-1+b by ring,eq,eq,eq] at e
    exact e

theorem second_line {g : F → F} (inj : Function.Injective g) (works : compatible g) :
    Plain g := by
  obtain ⟨k,e⟩ := any_mid inj
  exact (pin_mid inj e).resolve_right (fun c => no_second_cube c works)

theorem fixes_key {g : F → F} (line : Plain g) (k : F)
    (eqn : Mid (fun x => (g x-k)^3) k) : g k=k := by
  obtain ⟨a,b,n,e⟩ := line
  have slope₁ : g (k+1)-k = g k-k + a := by rw [e,e]; ring
  have slope₂ : g (k-1)-k = g k-k - a := by rw [e,e]; ring
  dsimp only [Mid] at eqn
  rw [slope₁,slope₂] at eqn
  apply sub_eq_zero.mp
  exact (show ∀ a u : F, a ≠ 0 → (u+a)^3+(u-a)^3=2*u^3 → u=0 by decide)
    _ _ n eqn

theorem unique_fixed {g : F → F} (line : Plain g) (proper : ¬ ∀ t, g t=t)
    (x y : F) (e : g x=x) (d : g y=y) : x=y := by
  obtain ⟨a,b,_,u⟩ := line
  have same : (a-1)*(x-y)=0 := by
    calc
      _ = (a*x+b-x)-(a*y+b-y) := by ring
      _ = 0 := by rw [← u,← u,e,d,sub_self,sub_self,sub_self]
  rcases mul_eq_zero.mp same with left|right
  · have h := sub_eq_zero.mp left
    subst a
    have g₀ : b=0 := by
      rw [u,one_mul] at e
      exact add_left_cancel (e.trans (add_zero x).symm)
    exact (proper (fun t => by rw [u,g₀,one_mul,add_zero])).elim
  · exact sub_eq_zero.mp right

/-- One common row permutation makes all fibre permutations affine. -/
@[expose]
def Uniform (P : Rays) : Prop :=
  ∃ s : Equiv.Perm F, ∀ k : F, Plain (fun x => P k (s x))

/-- One common row permutation leaves a single centered cubic fibre among affine fibres. -/
@[expose]
def Single (P : Rays) : Prop :=
  ∃ (s : Equiv.Perm F) (j b : F),
    Bent (fun x => P j (s x)) b ∧ ∀ k, k ≠ j → Plain (fun x => P k (s x))

theorem two_shape {P : Rays} {h : NZ} {s t : Equiv.Perm F}
    (hs : Midpoints P h s) (ht : Midpoints P h t) (distinct : s ≠ t) :
    Uniform P ∨ Single P := by
  let g := fun i => s.symm (t i)
  have injection : Function.Injective g := s.symm.injective.comp t.injective
  have proper : ¬ ∀ i, g i=i := by
    intro e
    apply distinct
    apply Equiv.ext
    intro i
    exact (congrArg s (e i).symm).trans (s.apply_symm_apply (t i))
  let f := fun i x => P (i*h.val) (s x)
  have first (i : F) : Plain (f i) ∨ Bent (f i) i :=
    pin_mid ((P (i*h.val)).injective.comp s.injective) (hs i)
  have other (i : F) : Mid (fun x => f i (g x)) i := by
    simpa only [f,g,Mid,Equiv.apply_symm_apply] using
      (show Mid (fun x => P (i*h.val) (t x)) i from ht i)
  have tilted (i : F) (c : Bent (f i) i) : Mid (fun x => (g x-i)^3) i := by
    obtain ⟨a,b,n,e⟩ := c
    exact (under_affine (f := fun x => f i (g x)) (g := fun x => (g x-i)^3)
      (b := b) n (fun x => e (g x)) i).mp (other i)
  have ok : compatible g := by
    intro i
    rcases first i with ⟨a,b,n,e⟩|c
    · exact Or.inl ((under_affine (f := fun x => f i (g x)) (g := g)
        (b := b) n (fun x => e (g x)) i).mp (other i))
    · exact Or.inr (tilted i c)
  have line := second_line injection ok
  have plain (k : F) (e : Plain (f (k/h.val))) : Plain (fun x => P k (s x)) := by
    simpa only [f,div_mul_cancel₀ _ h.property] using e
  by_cases all : ∀ i, Plain (f i)
  · exact Or.inl ⟨s,fun k => plain k (all _)⟩
  obtain ⟨j,miss⟩ := not_forall.mp all
  have c := (first j).resolve_left miss
  right
  refine ⟨s,j*h.val,j,c,?_⟩
  intro k ne
  apply plain k
  apply (first _).resolve_right
  intro d
  have same := unique_fixed line proper _ _ (fixes_key line _ (tilted _ d))
    (fixes_key line _ (tilted _ c))
  exact ne (by rw [← same,div_mul_cancel₀ _ h.property])

theorem sharp_shape {P : Rays} {T : PhaseTable} (e : 48 ≤ signed phase (letter P T)) :
    Uniform P ∨ Single P := by
  obtain ⟨h,s,t,hs,ht,d⟩ := two_returns e
  exact two_shape hs ht d

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.General
end
