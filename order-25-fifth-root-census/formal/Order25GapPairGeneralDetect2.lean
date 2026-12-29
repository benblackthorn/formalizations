module

public import Order25GapPairGeneralWalk

public section

/- Two copies of an active vector. A nonzero mixed start with the same linear
   relation after one lap must return to its exact state. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.General

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Encode the row and nonzero frequency as two base-five digits of a scalar in ℂ. -/
def code (u : State) : ℂ := ((u.1.val + 5*u.2.val.val : ℕ) : ℂ)

theorem unique_code : Function.Injective code := by
  intro u v e
  have n : u.1.val + 5*u.2.val.val = v.1.val + 5*v.2.val.val :=
    Nat.cast_injective (R := ℂ) e
  have h : ∀ a b : F, (a.val+5*b.val)%5=a.val ∧ (a.val+5*b.val)/5=b.val := by decide
  have v₁ := congrArg (fun j => j % 5) n
  have v₂ := congrArg (fun j => j / 5) n
  have back : ∀ a : F, (a.val : F) = a := by decide
  have eq {a b : F} (d : a.val = b.val) : a=b := by rw [← back a,d,back b]
  have s : u.1=v.1 := eq ((h u.1 u.2.val).1.symm.trans (v₁.trans (h v.1 v.2.val).1))
  have r : u.2.val=v.2.val := eq ((h u.1 u.2.val).2.symm.trans (v₂.trans (h v.1 v.2.val).2))
  exact Prod.ext s (Subtype.ext r)

/-- At this site x + cy vanishes and y is nonzero, so the two values determine c. -/
def along (x y : Modes) (h : NZ) (c : ℂ) (k : F) (u : State) : Prop :=
  siteValue x h k u + c * siteValue y h k u = 0 ∧ siteValue y h k u ≠ 0

variable {P : Rays} {T : PhaseTable} {x y : Modes} {h : NZ}

theorem follow (hx : Paths P T x) (hy : Paths P T y) {c : ℂ} {k : F} {u : State}
    (e : along x y h c k u) : along x y h c (k+h.val) (drive P h k u) := by
  obtain ⟨read,nz⟩ := e
  rw [forward hx,forward hy] at read
  rw [forward hy] at nz
  constructor
  · rw [mul_left_comm c,← mul_add] at read
    exact (mul_eq_zero.mp read).resolve_left (Strips.phase_nz _)
  · intro zero
    exact nz (by rw [zero,mul_zero])

theorem fixed_by_code (hx : Paths P T x) (hy : Paths P T y)
    (mix : ∀ u, siteValue x h 0 u + code u * siteValue y h 0 u = 0)
    (u : State) (nz : siteValue y h 0 u ≠ 0) : Closed P h u := by
  let v := fun i => drive P h (i*h.val)
  let u₁ := v 0 u
  let u₂ := v 1 u₁
  let u₃ := v 2 u₂
  let u₄ := v 3 u₃
  let u₅ := v 4 u₄
  have lift (i j : F) (ij : i+1=j) (w : State)
      (e : along x y h (code u) (i*h.val) w) :
      along x y h (code u) (j*h.val) (v i w) := by
    rw [← ij,add_mul,one_mul]
    exact follow hx hy e
  have t₀ : along x y h (code u) (0*h.val) u := by
    rw [zero_mul]
    exact ⟨mix u,nz⟩
  have t₁ := lift 0 1 (by decide) u t₀
  have t₂ := lift 1 2 (by decide) u₁ t₁
  have t₃ := lift 2 3 (by decide) u₂ t₂
  have t₄ := lift 3 4 (by decide) u₃ t₃
  have t₅ : along x y h (code u) (0*h.val) u₅ := lift 4 0 (by decide) u₄ t₄
  rw [zero_mul] at t₅
  have equal : code u * siteValue y h 0 u₅ = code u₅ * siteValue y h 0 u₅ :=
    add_left_cancel (t₅.1.trans (mix u₅).symm)
  have close : u = u₅ := unique_code (mul_right_cancel₀ t₅.2 equal)
  exact close_five u u₁ u₂ u₃ u₄ rfl rfl rfl rfl close

theorem vanishes (hx : Paths P T x)
    (flat : pureRead x = 0) (mixed : ∀ p u, siteValue x p 0 u = 0) : x = 0 := by
  have zero (p : NZ) (k : F) (u : State) : siteValue x p k u = 0 := by
    have run (n : ℕ) : ∀ (j : F), j+(n:F)*p.val = 0 → ∀ v, siteValue x p j v = 0 := by
      induction n with
      | zero =>
        intro j e v
        rw [Nat.cast_zero,zero_mul,add_zero] at e
        rw [e,mixed]
      | succ n ih =>
        intro j e v
        rw [Nat.cast_succ,add_mul,one_mul] at e
        have endAt : j+p.val+(n:F)*p.val=0 := by
          rw [show j+p.val+(n:F)*p.val=j+((n:F)*p.val+p.val) by ring,e]
        rw [forward hx,ih _ endAt,mul_zero]
    refine run ((-k)/p.val).val k ?_ u
    rw [(show ∀ z : F, (z.val:F) = z by decide) _,div_mul_cancel₀ _ p.property,add_neg_cancel]
  funext a w
  rcases a with ⟨s,k⟩
  rcases w with ⟨p,r⟩
  by_cases hp : p=0
  · subst p
    by_cases hr : r=0
    · subst r
      exact congrFun flat (.inl (s,k))
    · let f := fun t => x ((P k).symm t,k) (0,r)
      have move (t : F) : f t = f (t+r) := by
        have e := hx ((P k).symm t,k) ((P k).symm (t+r),k)
        simp only [startRay,endRay,toll,Equiv.apply_symm_apply,sub_self,
          show t+r-t=r by ring,neg_zero,LegendrePairs.Order25.Lines.tone_zero,one_mul] at e
        exact e
      have e := constant_step hr f move (P k s) (P k 0)
      simp only [f,Equiv.symm_apply_apply] at e
      exact e.trans (congrFun flat (.inr (.inl (k,⟨r,hr⟩))))
  · by_cases hr : r=0
    · subst r
      let f := fun t => x (s,t) (p,0)
      have move (t : F) : f t = f (t+p) := by
        have e := hx (s,t) (s,t+p)
        simp only [startRay,endRay,toll,sub_self,show t+p-t=p by ring,
          neg_zero,LegendrePairs.Order25.Lines.tone_zero,one_mul] at e
        exact e
      exact (constant_step hp f move k 0).trans
        (congrFun flat (.inr (.inr (s,⟨p,hp⟩))))
    · exact zero ⟨p,hp⟩ k (s,⟨r,hr⟩)

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.General
end
