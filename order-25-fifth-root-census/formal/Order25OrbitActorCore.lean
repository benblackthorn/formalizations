module

public import Order25OrbitStabilizer
import Order25OrbitStabilizerActor

public section

/- Full stabilizer, INCLUDING its identity. The fixed-column move is
   normalized by g d = 0 at the original column d. The original row a
   used to find partners is independent of d; no selected actors. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized

/-- The set of projective rows is unchanged by adding v to every row. -/
@[expose]
def Stable (A : Table) (v : Vec) : Prop :=
  ∀ z : Space, (∃ i, cls (moved A v i) = z) ↔ ∃ k, cls (A k) = z

/-- The projective classes of translation words preserving the row set. -/
abbrev Kernel (A : Table) := {z : Space // ∃ v : Vec, cls v = z ∧ Stable A v}

/-- Symmetries fixing all column labels with additive column phase zero at d. -/
abbrev Actor (A : Table) (d : Site) :=
  {p : Move // Reads p A A ∧ p.cols = Equiv.refl Site ∧ p.g d = 0}

/-- The negative column phase of a symmetry is the displacement of each projective row. -/
@[expose]
def displacement (p : Move) : Vec := fun j => -p.g j

variable {A : Table} {d : Site}

theorem acts (p : Actor A d) (i : Site) :
    cls (moved A (displacement p.val) i) = cls (A (p.val.rows i)) :=
  (row_step A (displacement p.val) d d i (p.val.rows i)).mpr
    (actor_shift p.property.1 p.property.2.1 d d i)

/-- Send a normalized symmetry to the projective class of its displacement. -/
@[expose]
def image (p : Actor A d) : Kernel A := by
  refine ⟨cls (displacement p.val), displacement p.val, rfl, ?_⟩
  intro y
  constructor
  · intro h
    obtain ⟨i,hi⟩ := h
    exact ⟨p.val.rows i,(acts p i).symm.trans hi⟩
  · intro h
    obtain ⟨k,hk⟩ := h
    refine ⟨p.val.rows.symm k, (acts p (p.val.rows.symm k)).trans ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hk

/-- No choice of representative affects the recovered phase. -/
theorem column_phase (p : Actor A d) (v : Vec) (h : (image p).val = cls v) (j : Site) :
    -p.val.g j = v j - v d := by
  have e := (class_at (displacement p.val) v d).mp h j
  simpa only [displacement, p.property.2.2, neg_zero, sub_zero] using e

theorem row_phase (p : Actor A d) (i : Site) :
    p.val.f i = A i d - A (p.val.rows i) d := by
  have e := p.property.1 i d
  rw [p.property.2.1, p.property.2.2, add_zero] at e
  change A i d = A (p.val.rows i) d + p.val.f i at e
  rw [e]
  ring

private theorem same_move {m n : Move} (hr : m.rows = n.rows) (hc : m.cols = n.cols)
    (hf : m.f = n.f) (hg : m.g = n.g) : m = n := by
  cases m with
  | mk r s u v =>
    cases n with
    | mk r' s' u' v' =>
      change r = r' at hr
      change s = s' at hc
      change u = u' at hf
      change v = v' at hg
      subst r'
      subst s'
      subst u'
      subst v'
      rfl

theorem image_injective (sep : Function.Injective (fun i => cls (A i))) :
    Function.Injective (image (A := A) (d := d)) := by
  intro p q eq
  have same : (image p).val = (image q).val := congrArg Subtype.val eq
  have hg : p.val.g = q.val.g := by
    funext j
    have e := (column_phase p (displacement q.val) same j).trans
      (column_phase q (displacement q.val) rfl j).symm
    calc
      _ = -(-p.val.g j) := (neg_neg _).symm
      _ = _ := by rw [e, neg_neg]
  have hv : displacement p.val = displacement q.val := by
    unfold displacement
    rw [hg]
  have hr : p.val.rows = q.val.rows := by
    apply Equiv.ext
    intro i
    apply sep
    exact (acts p i).symm.trans
      ((congrArg (fun v => cls (moved A v i)) hv).trans (acts q i))
  have hf : p.val.f = q.val.f := by
    funext i
    rw [row_phase p i, row_phase q i, hr]
  exact Subtype.ext (same_move hr (p.property.2.1.trans q.property.2.1.symm) hf hg)

theorem image_surjective (a d : Site) (sep : Function.Injective (fun i => cls (A i))) :
    Function.Surjective (image (A := A) (d := d)) := by
  intro z
  obtain ⟨v,hv,stable⟩ := z.property
  have step (i : Site) :
      ∃ k, ∀ j, N A a d k j = N A a d i j + (v j - v d) := by
    obtain ⟨k,hk⟩ := (stable (cls (moved A v i))).mp ⟨i,rfl⟩
    exact ⟨k,(row_step A v a d i k).mp hk.symm⟩
  obtain ⟨b,hb⟩ := step a
  have base (j : Site) : N A a d b j = v j - v d := by
    rw [hb j]
    simp only [N, sub_self, zero_add]
  have carries : Carries A a d b := by
    intro i
    obtain ⟨k,hk⟩ := step i
    exact ⟨k,fun j => by rw [base j]; exact hk j⟩
  obtain ⟨p,read,cols,_,_,g⟩ := make_actor a d b carries sep
  have fix : p.g d = 0 := by rw [g d, base d, sub_self, neg_zero]
  refine ⟨⟨p,read,cols,fix⟩,Subtype.ext ?_⟩
  change cls (displacement p) = z.val
  rw [← hv]
  apply (class_at _ _ d).mpr
  intro j
  unfold displacement
  rw [fix, neg_zero, sub_zero, g j, neg_neg, base j]

/-- No numerical premise: the inverse is the unique normalized move. -/
noncomputable def correspondence (a d : Site)
    (sep : Function.Injective (fun i => cls (A i))) : Actor A d ≃ Kernel A where
  toFun := image
  invFun z := Classical.choose (image_surjective a d sep z)
  left_inv p := image_injective sep (Classical.choose_spec (image_surjective a d sep (image p)))
  right_inv z := Classical.choose_spec (image_surjective a d sep z)

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized
