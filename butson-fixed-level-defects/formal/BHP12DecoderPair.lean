module

public import BHP12DecoderNormalize

public section

/- Every nonconstant tuple has a representative starting in colours A,B.
   The same row permutation fixes all five positions simultaneously. -/
noncomputable section

namespace Butson.DirectionLaw.Optimizer.Decoder
local notation "Z" => (ZMod 5)
/-- Normalized family beginning with the identity and the transposition of three and four. -/
@[expose] def chart (x y z : Hue) : Family 5 := fun i =>
  direction (if i=0 then .a else if i=1 then .b else if i=2 then x else if i=3 then y else z)

private theorem translate (hue : Hue) :
    hue = .a ∨ ∃ n e b : Z, e ≠ 0 ∧
      ∀ s : Z, direction hue s = e * direction .b (s+n) + b := by
  cases hue with
  | a => exact Or.inl rfl
  | b => exact Or.inr ⟨0,1,0,by decide⟩
  | c => exact Or.inr ⟨1,1,4,by decide⟩
  | d => exact Or.inr ⟨2,3,4,by decide⟩
  | e => exact Or.inr ⟨4,3,1,by decide⟩
  | f => exact Or.inr ⟨3,4,4,by decide⟩

private theorem self (f : Equiv.Perm Z) : At f (direction .a) f := by
  refine ⟨1,0,?_⟩
  intro s
  change f s = (1 : Z)*direction .a (f s)+0
  rw [neutral,one_mul,add_zero]

private theorem normalize_pair (f g : Equiv.Perm Z) (bad : ¬ At g (direction .a) f) :
    ∃ σ : Equiv.Perm Z, At f (direction .a) σ ∧ At g (direction .b) σ := by
  obtain ⟨hue,ha⟩ := normalize g f
  rcases translate hue with h | ⟨n,e,b,he,step⟩
  · subst hue
    exact False.elim (bad ha)
  obtain ⟨c,d,h⟩ := ha
  let σ := f.trans (fibre 1 n)
  have sh (s : Z) : σ s = f s+n := by
    change (1 : Z)*f s+n = f s+n
    rw [one_mul]
  refine ⟨σ,⟨1,-n,?_⟩,⟨c * unitAt e he,c.val*b+d,?_⟩⟩
  · intro s
    change f s = (1 : Z)*direction .a (σ s)+(-n)
    rw [neutral,sh,one_mul]
    ring
  · intro s
    change g s = (c.val*e)*direction .b (σ s)+(c.val*b+d)
    rw [h s,step,sh]
    ring

private theorem cover_chart (π : Family 5) (σ : Equiv.Perm Z) (A : Zˣ)
    (x y z : Hue)
    (at0 : At (π 0) (direction .a) σ)
    (at1 : At (π A.val) (direction .b) σ)
    (at2 : At (π (A.val*2)) (direction x) σ)
    (at3 : At (π (A.val*3)) (direction y) σ)
    (at4 : At (π (A.val*4)) (direction z) σ) :
    Related (chart x y z) π := by
  have localStep (i : Z) : At (π (A.val*i)) (chart x y z i) σ := by
    rcases five i with e|e|e|e|e <;> subst i
    · rw [mul_zero]; exact at0
    · rw [mul_one]; exact at1
    · exact at2
    · exact at3
    · exact at4
  apply pack _ _ σ A⁻¹ 0
  intro k
  have hk := localStep (A.inv*k)
  rw [← mul_assoc,A.val_inv,one_mul] at hk
  rw [add_zero]
  exact hk

theorem chart_or_plain (π : Family 5) :
    Related plain π ∨ ∃ x y z : Hue, Related (chart x y z) π := by
  classical
  by_cases h : ∀ k : Z, At (π k) (direction .a) (π 0)
  · left
    apply pack _ _ (π 0) 1 0
    intro k
    obtain ⟨c,b,hk⟩ := h k
    refine ⟨c,b,?_⟩
    intro s
    have e := hk s
    rw [neutral] at e
    exact e
  right
  have ht : ∃ j : Z, ¬ At (π j) (direction .a) (π 0) := by
    by_contra hn
    exact h (fun j => Classical.byContradiction (fun hj => hn ⟨j,hj⟩))
  obtain ⟨j,hj⟩ := ht
  have nz : j ≠ 0 := by
    intro e
    subst j
    exact hj (self (π 0))
  let A := unitAt j nz
  obtain ⟨σ,a,b⟩ := normalize_pair (π 0) (π j) hj
  obtain ⟨x,hx⟩ := normalize (π (A.val*2)) σ
  obtain ⟨y,hy⟩ := normalize (π (A.val*3)) σ
  obtain ⟨z,hz⟩ := normalize (π (A.val*4)) σ
  exact ⟨x,y,z,cover_chart π σ A x y z a b hx hy hz⟩

end Butson.DirectionLaw.Optimizer.Decoder
