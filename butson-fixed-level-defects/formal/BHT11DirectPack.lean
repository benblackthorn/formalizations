module

public import BHT11DirectLoss

public section

noncomputable section
namespace BHT11Direct.Sectors
open scoped Classical

variable {q p r : ℕ} {ζ η : ℂ}

/-- The frequency cell lies on one of the lines indexed by the extra labels. -/
abbrev present (P : Cell q p r) : Prop := ∃ j : Label q p r, slot j P.2.2.1 = P

/-- The support is a disjoint union of literal lines, with no averaging. -/
def pad (η : ℂ) (ρ : ZMod q →+* ZMod p) (f : Label q p r → ℂ) (P : Cell q p r) : ℂ :=
  if h : present P then
    phase η (phaseAt ρ (Classical.choose h) P.2.2.1) * f (Classical.choose h)
  else 0

theorem on_slot (η : ℂ) (ρ : ZMod q →+* ZMod p) (f : Label q p r → ℂ)
    (j : Label q p r) (s : ZMod q) :
    pad η ρ f (slot j s) = phase η (phaseAt ρ j s) * f j := by
  have h : present (slot j s) := ⟨j,rfl⟩
  have e : Classical.choose h = j := slot_injective s (Classical.choose_spec h)
  rw [pad,dite_eq_left h,e]; rfl

theorem stays_out {P : Cell q p r} (u : (ZMod q)ˣ) (h : ¬ present P) :
    ¬ present (go u P) := by
  rintro ⟨j,hj⟩
  let t := (go u P).2.2.1 - jump j.1.2 u
  have z : slot j t = P := by
    apply go_injective u
    rw [go_slot,show t + jump j.1.2 u = (go u P).2.2.1 from sub_add_cancel _ _]
    exact hj
  apply h
  rw [← z]
  exact ⟨j,rfl⟩

theorem packed (law : RootLaw p η) (root : RootLaw q ζ) (ρ : ZMod q →+* ZMod p)
    (f : Label q p r → ℂ) : pad η ρ f ∈ Single ζ η ρ r := by
  intro u hu P
  change u = 1 at hu
  subst u
  by_cases h : present P
  · obtain ⟨j,hj⟩ := h
    have step (s : ZMod q) : pad η ρ f (slot j s) =
        ratio ζ η ρ 1 (slot j s) * pad η ρ f (go 1 (slot j s)) := by
      rw [go_slot,on_slot,on_slot,push_one law root ρ j s,mul_assoc]
    rw [← hj]
    exact step _
  · have g := stays_out 1 h
    rw [pad,dite_eq_right h,pad,dite_eq_right g,mul_zero]

private theorem pad_add (η : ℂ) (ρ : ZMod q →+* ZMod p) (f g : Label q p r → ℂ)
    (P : Cell q p r) : pad η ρ (f+g) P = pad η ρ f P + pad η ρ g P := by
  unfold pad
  by_cases h : present P
  · simp only [dite_eq_left h,Pi.add_apply,mul_add]
  · simp only [dite_eq_right h,add_zero]

private theorem pad_smul (η : ℂ) (ρ : ZMod q →+* ZMod p) (c : ℂ)
    (f : Label q p r → ℂ) (P : Cell q p r) : pad η ρ (c • f) P = c * pad η ρ f P := by
  unfold pad
  by_cases h : present P
  · simp only [dite_eq_left h,Pi.smul_apply,smul_eq_mul]
    ring
  · simp only [dite_eq_right h,mul_zero]

/-- Add arbitrary line amplitudes to a simultaneous solution to obtain a single-twist solution. -/
def merge (law : RootLaw p η) (root : RootLaw q ζ) (ρ : ZMod q →+* ZMod p)
    (r : ℕ) : (↥(Joint ζ η ρ r) × (Label q p r → ℂ)) →ₗ[ℂ] ↥(Single ζ η ρ r) where
  toFun x := ⟨x.1.val + pad η ρ x.2, (Single ζ η ρ r).add_mem
    (fun u _ => x.1.property u trivial) (packed law root ρ x.2)⟩
  map_add' x y := by
    apply Subtype.ext
    funext P
    change x.1.val P + y.1.val P + pad η ρ (x.2+y.2) P =
      x.1.val P + pad η ρ x.2 P + (y.1.val P + pad η ρ y.2 P)
    rw [pad_add]
    ring
  map_smul' c x := by
    apply Subtype.ext
    funext P
    change c * x.1.val P + pad η ρ (c • x.2) P = c * (x.1.val P + pad η ρ x.2 P)
    rw [pad_smul,mul_add]

theorem independent [NeZero q] (law : RootLaw p η) (root : RootLaw q ζ)
    (faith : Function.Injective (fun v : ZMod q => phase ζ v))
    (liftNat : ∀ t : ZMod q, ∃ n : ℕ, (n : ZMod q) = t)
    (two : (2 : ZMod q) ≠ 0) (ρ : ZMod q →+* ZMod p) (r : ℕ) :
    Function.Injective (merge law root ρ r) := by
  have read (x : ↥(Joint ζ η ρ r) × (Label q p r → ℂ)) (j : Label q p r) :
      (merge law root ρ r x).val (slot j 0) = x.2 j := by
    change x.1.val (slot j 0) + pad η ρ x.2 (slot j 0) = _
    rw [lost law root faith liftNat two ρ x.1 j,on_slot,phase_origin,law.at_zero,
      one_mul,zero_add]
  intro x y h
  have e (P : Cell q p r) := congrArg (fun M : ↥(Single ζ η ρ r) => M.val P) h
  have f : x.2 = y.2 := by
    funext j
    exact (read x j).symm.trans ((e (slot j 0)).trans (read y j))
  refine Prod.ext ?_ f
  apply Subtype.ext
  funext P
  have t : x.1.val P + pad η ρ x.2 P = y.1.val P + pad η ρ y.2 P := e P
  rw [f] at t
  exact add_right_cancel t

end BHT11Direct.Sectors
