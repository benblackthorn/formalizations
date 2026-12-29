module

public import BHP8AxisGram

public section

/- Literal block restrictions. Off-diagonal zeros are supplied in one
   direction only; the reverse identities use self-adjointness. -/
noncomputable section

namespace Butson.EightMoment.Rotation

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Orthogonal splitting of the 36 phase directions into blocks of sizes nine, nine and eighteen. -/
structure Partition (K L M : Mat ι) : Prop where
  /-- Projection onto the first nine-dimensional rotation space. -/
  fst : Projection K 9
  /-- Projection onto the second nine-dimensional rotation space. -/
  snd : Projection L 9
  /-- Projection onto the eighteen-dimensional complement of both rotation spaces. -/
  fin : Projection M 18
  /-- The two rotation spaces are orthogonal. -/
  kl : K * L = 0
  /-- The first rotation space is perpendicular to the complement. -/
  km : K * M = 0
  /-- The second rotation space is perpendicular to the complement. -/
  lm : L * M = 0
  /-- The three projections sum to the identity. -/
  cover : K + L + M = 1

variable {K L M A : Mat ι}

/-- Project a vector into the subspace fixed by the chosen projection. -/
def cut {d : ℕ} (p : Projection K d) (x : Vec ι) : block K :=
  ⟨K.mulVec x,by
    change K.mulVec (K.mulVec x) = K.mulVec x
    rw [Matrix.mulVec_mulVec,p.idem]⟩

omit [DecidableEq ι] in
private theorem back {d e : ℕ} (u : Projection K d) (v : Projection L e)
    (h : K * L = 0) : L * K = 0 := by
  have g := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul,u.self,v.self,Matrix.conjTranspose_zero] at g
  exact g

private theorem off {X Y : Mat ι} (h : X * Y = 0) (v : block Y) :
    X.mulVec v.val = 0 := by
  exact (congrArg X.mulVec (on_block v).symm).trans (by
    rw [Matrix.mulVec_mulVec,h,Matrix.zero_mulVec])

/-- Split a vector into the three components and reconstruct it by addition. -/
def separate (p : Partition K L M) :
    Vec ι ≃ₗ[ℂ] (↥(block K) × ↥(block L) × ↥(block M)) where
  toFun x := (cut p.fst x,cut p.snd x,cut p.fin x)
  invFun v := v.1.val + v.2.1.val + v.2.2.val
  left_inv x := by
    change K.mulVec x + L.mulVec x + M.mulVec x = x
    rw [← Matrix.add_mulVec,← Matrix.add_mulVec,p.cover,Matrix.one_mulVec]
  right_inv v := by
    apply Prod.ext
    · apply Subtype.ext
      change K.mulVec (v.1.val + v.2.1.val + v.2.2.val) = v.1.val
      rw [Matrix.mulVec_add,Matrix.mulVec_add,on_block v.1,
        off p.kl v.2.1,off p.km v.2.2,add_zero,add_zero]
    apply Prod.ext
    · apply Subtype.ext
      change L.mulVec (v.1.val + v.2.1.val + v.2.2.val) = v.2.1.val
      rw [Matrix.mulVec_add,Matrix.mulVec_add,off (back p.fst p.snd p.kl) v.1,
        on_block v.2.1,off p.lm v.2.2,zero_add,add_zero]
    · apply Subtype.ext
      change M.mulVec (v.1.val + v.2.1.val + v.2.2.val) = v.2.2.val
      rw [Matrix.mulVec_add,Matrix.mulVec_add,off (back p.fst p.fin p.km) v.1,
        off (back p.snd p.fin p.lm) v.2.1,on_block v.2.2,zero_add,zero_add]
  map_add' x y :=
    Prod.ext (Subtype.ext (Matrix.mulVec_add K x y))
      (Prod.ext (Subtype.ext (Matrix.mulVec_add L x y))
        (Subtype.ext (Matrix.mulVec_add M x y)))
  map_smul' a x :=
    Prod.ext (Subtype.ext (Matrix.mulVec_smul K a x))
      (Prod.ext (Subtype.ext (Matrix.mulVec_smul L a x))
        (Subtype.ext (Matrix.mulVec_smul M a x)))

/-- Acting on a vector agrees in every component with acting on that component separately. -/
@[expose] def Aligned (p : Partition K L M) (A : Mat ι) : Prop :=
  ∀ x : Vec ι,
    (separate p (A.mulVec x)).1.val = A.mulVec (separate p x).1.val ∧
    (separate p (A.mulVec x)).2.1.val = A.mulVec (separate p x).2.1.val ∧
    (separate p (A.mulVec x)).2.2.val = A.mulVec (separate p x).2.2.val

theorem align (p : Partition K L M) (hK : K*A = A*K)
    (hL : L*A = A*L) (hM : M*A = A*M) : Aligned p A := by
  intro x
  change K.mulVec (A.mulVec x) = A.mulVec (K.mulVec x) ∧
    L.mulVec (A.mulVec x) = A.mulVec (L.mulVec x) ∧ M.mulVec (A.mulVec x) = A.mulVec (M.mulVec x)
  refine ⟨?_,?_,?_⟩ <;> simp only [Matrix.mulVec_mulVec,hK,hL,hM]

end Butson.EightMoment.Rotation
