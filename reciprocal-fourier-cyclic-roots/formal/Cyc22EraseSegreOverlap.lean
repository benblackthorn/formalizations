module

public import Cyc22EraseResidueFactor
public import Cyc22EraseSegreGenerate

public section

/- The map from the marked gauge chart goes TO the overlap.
   No map from the whole compact algebra to the gauge is used. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
open scoped BigOperators Classical
open Transfer Transfer.Residue

variable {S T : Type} [CommRing S] [Algebra ℂ S] [CommRing T] [Algebra ℂ T]
variable {F : G → G → S} {coeff : G × G → ℂ} {p : S →ₐ[ℂ] ℂ}
variable {ρ : S →ₐ[ℂ] T} {t : T →ₐ[ℂ] ℂ}
variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}
variable {c : Choice q k h w} {φ : special c →ₐ[ℂ] T}

/-- Normalized wave and line product in the special fibre. -/
@[expose] def gaugeProduct (c : Choice q k h w) (i j : G) : special c :=
  algebraMap ℂ (special c) ((wave q w c.L * h c.I)⁻¹) *
    project c (varAt (.time i)) * project c (varAt (.first j))

/-- Agreement with the normalized products up to the reference entry. -/
@[expose] def OverlapRows (c : Choice q k h w) (F : G → G → S)
    (ρ : S →ₐ[ℂ] T) (φ : special c →ₐ[ℂ] T) : Prop :=
  ∀ i j, ρ (F i j) = ρ (F c.L c.I) * φ (gaugeProduct c i j)

theorem eval_product (site : Site c (t.comp φ)) (i j : G) :
    t (φ (gaugeProduct c i j)) =
      (wave q w c.L * h c.I)⁻¹ * wave q w i * h j := by
  have tx : (t.comp φ) (project c (varAt (.time i))) = wave q w i := site.markX i
  have td : (t.comp φ) (project c (varAt (.first j))) = h j := site.markD j
  change (t.comp φ) (gaugeProduct c i j) = _
  rw [gaugeProduct,map_mul,map_mul,(t.comp φ).commutes,tx,td]
  rfl

theorem image_of_overlap (loc : Principal ρ (F c.L c.I))
    (mark : ∀ x, t (ρ x) = p x) (rows : OverlapRows c F ρ φ)
    (site : Site c (t.comp φ)) (line : Lines q k.val.1 k.val.2 h w) :
    SegreRead F k p := by
  have d := denominator_nonzero loc mark
  refine ⟨h,w,line,p (F c.L c.I) * (wave q w c.L * h c.I)⁻¹,
    mul_ne_zero d (inv_ne_zero (mul_ne_zero c.nzX c.nzD)),?_⟩
  intro i j
  rw [← mark (F i j),rows i j,map_mul,mark,eval_product site]
  ring

theorem local_on_overlap (gen : Function.Surjective (segreMap F))
    (section_one : reference F coeff = 1) (loc : Principal ρ (F c.L c.I))
    (mark : ∀ x, t (ρ x) = p x) (rows : OverlapRows c F ρ φ)
    {e : special c} (sel : Selects (t.comp φ) e)
    (x : S) (hx : p x = 0) : ∃ a : S, p a ≠ 0 ∧ a*x = 0 := by
  let σ : S →ₐ[ℂ] T := (fromScalar (S := T)).comp p
  let d := F c.L c.I
  let B := φ e * algebraMap ℂ T (p d)
  let C := φ e * ρ d
  have nd : p d ≠ 0 := denominator_nonzero loc mark
  have good : t B ≠ 0 := by
    have se : t (φ e) = 1 := sel.1
    unfold B
    rw [map_mul,se,one_mul,t.commutes]
    exact nd
  have scalar (z : special c) : φ e * φ z = φ e * algebraMap ℂ T (t (φ z)) := by
    have u := congrArg φ (sel.2.2 z)
    rw [map_mul,map_mul,φ.commutes] at u
    exact u
  have cross (i j : G) : B * ρ (F i j) = C * σ (F i j) := by
    let z := gaugeProduct c i j
    have key : ρ (F i j) = ρ d * φ z := rows i j
    have val : p (F i j) = p d * t (φ z) := by
      rw [← mark (F i j),key,map_mul,mark]
    change (φ e * algebraMap ℂ T (p d)) * ρ (F i j) =
      (φ e * ρ d) * algebraMap ℂ T (p (F i j))
    rw [key,val,map_mul]
    calc
      _ = (φ e * φ z) * (algebraMap ℂ T (p d) * ρ d) := by ring
      _ = _ := by rw [scalar z]; ring
  have eq : B = C := on_reference section_one cross
  have every (i j : G) : B * ρ (F i j) = B * σ (F i j) := by
    exact (cross i j).trans (congrArg (· * σ (F i j)) eq.symm)
  exact descend_selector loc mark good (on_all gen every) x hx

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
