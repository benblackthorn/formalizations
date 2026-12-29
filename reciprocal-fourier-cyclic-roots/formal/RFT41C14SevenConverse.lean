module

public import RFT41C14SevenWeighted

public section

/- The converse cancels two complete four-term exponent words. It is not a lift of the moment
equations by fiat. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Fourteen.Newton

variable {ψ : ℂ} {C D A B u v d : I}
attribute [local instance] RF.T41.Fourteen.primeSeven

private theorem exchange (L : I → ℂ) (p q : I) : quad L q p=quad L p q := by
  unfold quad
  rw [show q+p=p+q by ring,show q-p= -p+q by ring,show -q+p=p-q by ring,
    show -q-p= -p-q by ring]
  ring

private theorem reflect (L : I → ℂ) (p q : I) : quad L (-p) q= -quad L p q := by
  simp only [quad,neg_neg]
  ring

private theorem reflect_right (L : I → ℂ) (p q : I) :
    quad L p (-q)= -quad L p q := by
  rw [exchange L (-q) p,reflect,exchange L p q]

private theorem turn (L : I → ℂ) (C A B u : I) :
    mark L C B A (1-u)=mark L C A B u := by
  unfold mark
  rw [show B*(1-u)= -(B*(u-1)) by ring,show A*(1-u-1)= -(A*u) by ring,
    reflect,reflect_right,neg_neg,exchange _ (A*u) (B*(u-1))]

private theorem primary (L : I → ℂ) (C B : I) :
    MarkSum L C C (2*B) B 2 4=0 := by
  have a : (2*B)*4=B := by
    rw [show (2*B)*4=(8:I)*B by ring,show (8:I)=1 by decide,one_mul]
  have b : B*(4-1)= -(4*B) := by
    rw [show (4:I)-1= -4 by decide]
    ring
  unfold MarkSum mark
  rw [show (2*B)*2=4*B by ring,show B*(2-1)=B by ring,a,b,
    reflect_right,exchange _ (4*B) B,add_neg_cancel]

private theorem primary_sign (L : I → ℂ) (C : I) (sig : Twice A B) :
    MarkSum L C C A B 2 4=0 := by
  rcases sig with e|e
  · rw [e,primary]
  · have rev (t : I) : mark L C (-(2*B)) B t= -mark L C (2*B) B t := by
      unfold mark
      rw [neg_mul,reflect]
    rw [e,MarkSum,rev,rev]
    have h := primary L C B
    unfold MarkSum at h
    linear_combination -h

theorem rule_sufficient (L : I → ℂ) (C : I) (r : Rule u v A B) :
    MarkSum L C C A B u v=0 := by
  have swap (p q : I) : MarkSum L C C A B q p=MarkSum L C C A B p q :=
    add_comm _ _
  rcases r with ⟨p,s⟩|⟨p,s⟩
  · rcases p with ⟨x,y⟩|⟨x,y⟩
    · rw [x,y,primary_sign L C s]
    · rw [x,y,swap 2 4,primary_sign L C s]
  · have eq : MarkSum L C C A B (-1) 4=0 := by
      rw [MarkSum,← turn L C A B (-1),← turn L C A B 4,
        show (1:I)- -1=2 by decide,show (1:I)-4=4 by decide]
      exact primary_sign L C s
    rcases p with ⟨x,y⟩|⟨x,y⟩
    · rw [x,y,eq]
    · rw [x,y,swap (-1) 4,eq]

theorem mark_iff (hp : IsPrimitiveRoot ψ 7) (na : A≠0) (nb : B≠0)
    (u0 : u≠0) (u1 : u≠1) (uv : u≠v) :
    MarkSum (wave ψ) C D A B u v=0 ↔ C=D ∧ Rule u v A B := by
  constructor
  · intro eq
    obtain ⟨bal,eqc,rat⟩ := weighted hp na nb u0 u1 uv eq
    exact ⟨eqc,ratio_rule u0 u1 bal rat⟩
  · rintro ⟨rfl,r⟩
    exact rule_sufficient _ _ r

theorem axis_iff (dn : d≠0) (uv : u≠v) (a b y z : I) :
    axis d a b y z u=axis d a b y z v ↔ y+z=a+b := by
  unfold axis
  constructor
  · intro eq
    apply mul_left_cancel₀ (mul_ne_zero dn (sub_ne_zero.mpr uv))
    linear_combination eq
  · intro eq
    rw [eq]
    ring

theorem twice_scale (dn : d≠0) (A B : I) : Twice (d*A) (d*B) ↔ Twice A B := by
  constructor
  · rintro (x|x)
    · exact Or.inl (mul_left_cancel₀ dn (by linear_combination x))
    · exact Or.inr (mul_left_cancel₀ dn (by linear_combination x))
  · rintro (x|x)
    · exact Or.inl (by linear_combination d*x)
    · exact Or.inr (by linear_combination d*x)

theorem rule_scale (dn : d≠0) (u v A B : I) :
    Rule u v (d*A) (d*B) ↔ Rule u v A B := by
  rw [Rule,Rule,twice_scale dn,twice_scale dn]

end RF.T41.Fourteen.Rows.Seven
