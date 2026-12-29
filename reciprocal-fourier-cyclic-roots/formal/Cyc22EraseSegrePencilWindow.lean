module

public import Cyc22EraseSegrePencilProject

public section

namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Pencil
open scoped BigOperators Classical
noncomputable section

variable {R V : Type} [CommRing R] [Algebra ℂ R] [CommRing V] [Algebra ℂ V]
variable {q a : ℂ}

/-- Product of the radial coordinate and the two possible pencil charges. -/
@[expose] def denominator (g s : R) := g * ((1+s) * charge s 0)

theorem denominator_map (r : R →ₐ[ℂ] V) (g s : R) :
    r (denominator g s) = denominator (r g) (r s) := by
  simp only [denominator,charge,map_mul,map_add,map_one,r.commutes]

theorem inverses (g s v : R) (hv : v * denominator g s = 1) :
    (∃ c : R, c * g = 1) ∧ ∃ b : G → R, ∀ i, b i * charge s i = 1 := by
  unfold denominator at hv
  refine ⟨⟨v * ((1+s) * charge s 0),?_⟩,fun i => if i = 0 then v*g*(1+s) else
    v*g*charge s 0,?_⟩
  · refine Eq.trans ?_ hv
    ring
  · intro i
    by_cases e : i = 0
    · subst i
      dsimp only
      rw [ite_eq_left rfl]
      refine Eq.trans ?_ hv
      ring
    · dsimp only
      rw [ite_eq_right e,off_charge _ _ e]
      refine Eq.trans ?_ hv
      ring

theorem ignore_charges {s g x : R} {n : ℕ} (hx : s * x = 0) :
    denominator g s ^ n * x = g ^ n * x := by
  have h₀ : charge s 0 * x = x := by
    rw [charge,add_mul,one_mul,mul_comm s,mul_assoc,hx,mul_zero,add_zero]
  have h : denominator g s * x = g * x := by
    rw [denominator,mul_assoc,mul_assoc,h₀,add_mul,one_mul,hx,add_zero]
  induction n with
  | zero => rw [pow_zero,pow_zero]
  | succ n ih =>
    rw [pow_succ,mul_assoc,h,mul_left_comm,ih,← mul_assoc,← pow_succ']

/- A section-open inverse is manufactured in the pencil itself.
   We may not infer regularity after an arbitrary base change. -/
theorem readable (reg : RegularAt (embedRaw q param))
    (r : Track (finalPlane q a) q →ₐ[ℂ] R)
    (c : R) (hc : c * r (sheetAt q a).g = 1)
    (b : G → R) (hb : ∀ i, b i * charge (r (sheetAt q a).s) i = 1)
    {x : Track (finalPlane q a) q} (hx : (sheetAt q a).s * x = 0) :
    r x = 0 := by
  obtain ⟨π,ps,pF,pH,pw⟩ := encode_track (q := q) (a := a) r c hc b hb
  rcases canonicalOpen (window q a) with @⟨B,ringB,algB,ρ,loc⟩
  let : CommRing B := ringB
  let : Algebra ℂ B := algB
  obtain ⟨v,hv⟩ := loc.unit
  obtain ⟨u,us,ug,uF,uH⟩ := section_lift (q := q) (a := a) ρ v hv
  have dead : u x = 0 :=
    principal_regular loc reg _ (by rw [← us,← map_mul,hx,map_zero])
  obtain ⟨h,lift⟩ := open_lift loc π (r (sheetAt q a).g) (by rw [pw,mul_comm,hc])
  have hv' : h v = r (sheetAt q a).g := by
    have z := congrArg h hv
    rw [map_mul,lift,pw,map_one] at z
    calc
      h v = h v * (c * r (sheetAt q a).g) := by rw [hc,mul_one]
      _ = r (sheetAt q a).g := by rw [← mul_assoc,z,one_mul]
  have eqn : (h.comp u) x = r x := by
    apply same_track (q := q) (a := a)
    · change h (u (sheetAt q a).s) = _
      rw [us,lift,ps]
    · change h (u (sheetAt q a).g) = _
      rw [ug,hv']
    · intro i j
      change h (u ((sheetAt q a).F i j)) = _
      rw [uF,map_mul,hv',lift,pF,← mul_assoc,mul_comm _ c,hc,one_mul]
    · intro i j
      change h (u ((sheetAt q a).H i j)) = _
      rw [uH,map_mul,hv',lift,pH,← mul_assoc,mul_comm _ c,hc,one_mul]
  rw [← eqn]
  change h (u x) = 0
  rw [dead,map_zero]

end
end Plane.Interior.Spread.Pencil
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
