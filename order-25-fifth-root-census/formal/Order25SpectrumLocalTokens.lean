module

public import Order25SpectrumLocalJoint
import Mathlib.Algebra.Field.ZMod

public section

/- One literal representative per line. The ordered frequency (p,r) translates
   by (r,p), not by (p,r). -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.LocalPacket

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open General.UniformCase (pt)

/-- An unmixed component or a mixed line specified by its intercept and two nonzero frequencies. -/
abbrev Token := Pure ⊕ (F × NZ × NZ)
/-- A representative site for each label, chosen in fibre zero for mixed lines. -/
@[expose] def home : Token → Axis × Axis
  | .inl a => source a
  | .inr (a,p,r) => ((a,0),(p.val,r.val))

/-- Assign each mode its unmixed label or the intercept and frequencies of its mixed line. -/
def tag (a p : Axis) : Token :=
  if hp : p.1=0 then
    if hr : p.2=0 then .inl (.inl a)
    else .inl (.inr (.inl (a.2,⟨p.2,hr⟩)))
  else if hr : p.2=0 then .inl (.inr (.inr (a.1,⟨p.1,hp⟩)))
  else .inr (a.1-a.2*(p.2/p.1),⟨p.1,hp⟩,⟨p.2,hr⟩)

theorem tag_home (t : Token) : tag (home t).1 (home t).2 = t := by
  rcases t with t | ⟨a,p,r⟩
  · rcases t with a | t
    · simp [tag,home,source]
    · rcases t with ⟨k,r⟩ | ⟨s,p⟩
      · simp [tag,home,source,r.property]
      · simp [tag,home,source,p.property]
  · simp [tag,home,p.property,r.property]

theorem tag_shift (a p : Axis) (i : F) :
    tag (pt a p i) p = tag a p := by
  by_cases hp : p.1=0
  · by_cases hr : p.2=0
    · simp [tag,pt,hp,hr]
    · simp [tag,pt,hp,hr]
  by_cases hr : p.2=0
  · simp [tag,pt,hp,hr]
  have key : a.1+i*p.2-(a.2+i*p.1)*(p.2/p.1) = a.1-a.2*(p.2/p.1) := by
    rw [add_mul,mul_assoc i p.1,show p.1*(p.2/p.1)=p.2 by rw [mul_comm,div_mul_cancel₀ _ hp]]
    ring
  simp [tag,pt,hp,hr,key]

theorem home_reach (a p : Axis) : ∃ i, home (tag a p) = (pt a p i,p) := by
  rcases a with ⟨s,k⟩
  rcases p with ⟨p,r⟩
  by_cases hp : p=0
  · subst p
    by_cases hr : r=0
    · subst r
      exact ⟨0,by simp [tag,home,source,pt]⟩
    · exact ⟨-s/r,by simp [tag,home,source,pt,hr,div_mul_cancel₀ _ hr]⟩
  refine ⟨-k/p,?_⟩
  by_cases hr : r=0
  · subst r
    simp [tag,home,source,pt,hp,div_mul_cancel₀ _ hp]
  have offset : s+(-k/p)*r=s-k*(r/p) := by simp only [div_eq_mul_inv]; ring
  simp only [tag,dite_eq_right hp,dite_eq_right hr,
      home,pt,offset,div_mul_cancel₀ _ hp,add_neg_cancel]

theorem permitted_shift (n : Fin 6) (a p : Axis) (i : F) :
    openAt n (pt a p i) p ↔ openAt n a p := by
  by_cases h : p.1+p.2=0
  · have e : (pt a p i).1+(pt a p i).2 = a.1+a.2 := by
      calc
        _ = a.1+a.2+i*(p.1+p.2) := by simp only [pt]; ring
        _ = _ := by rw [h,mul_zero,add_zero]
    rw [openAt,e,openAt]
  · simp [openAt,h]

/-- The representative site passes the support test for the selected phase. -/
@[expose] def allowed (n : Fin 6) (t : Token) := openAt n (home t).1 (home t).2
instance decAllowed (n : Fin 6) : DecidablePred (allowed n) := fun t => by
  unfold allowed openAt
  infer_instance
/-- Labels of the lines that can support a joint solution for representative n. -/
abbrev Lane (n : Fin 6) := {t : Token // allowed n t}

theorem all_allowed (t : Token) : allowed 0 t := Or.inr (Or.inr (Or.inl rfl))

theorem allowed_tag (n : Fin 6) (a p : Axis) : allowed n (tag a p) ↔ openAt n a p := by
  obtain ⟨i,r⟩ := home_reach a p
  unfold allowed
  rw [r]
  exact permitted_shift n a p i

theorem pure_allowed (n : Fin 6) (t : Pure) : allowed n (.inl t) := by
  rcases t with a | t
  · exact Or.inl rfl
  · rcases t with ⟨k,r⟩ | ⟨s,p⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

theorem mixed_allowed (n : Fin 6) (a : F) (p r : NZ) :
    allowed n (.inr (a,p,r)) ↔ n=0 ∨ (n=5 ∧ a=0 ∧ p.val+r.val=0) := by
  simp [allowed,openAt,home,p.property,r.property]

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.LocalPacket
end
