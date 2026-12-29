module

public import BHT4BlockTransfer
public import BHP3GaussRestriction
public import BHP3GaussProviderR2

public section

/- The restriction theorem acts on literal χ (2*d),
   whereas the actual ambient operators use d. The same map J is
   used twice; the right action has multiplier 2 and inverse index 3. -/
namespace BHT4Block

open BHP3Rect BHP3Rect.Gauss BHP3Rect.Integral

theorem site_injective (χ : Phase ℂ) : Function.Injective (genericSite χ) := by
  intro x y h
  have same (a : Bits) : genericIn x a = genericIn y a := by
    simpa only [genericSite, origin] using congrFun h (site a 0)
  funext i
  fin_cases i
  · exact same (false,false)
  · exact same (true,false)
  · exact same (true,true)

private theorem scalar_in (c : ℂ) (x : Fin 3 → ℂ) (a : Bits) :
    genericIn (c • x) a = c * genericIn x a := by
  rcases a with ⟨p,q⟩
  cases p <;> cases q <;> simp [genericIn, Pi.smul_apply, smul_eq_mul]

private theorem scalar_site (χ : Phase ℂ) (c : ℂ) (x : Fin 3 → ℂ) :
    genericSite χ (c • x) = c • genericSite χ x := by
  funext a
  simp only [genericSite, expand, scalar_in, Pi.smul_apply, smul_eq_mul]
  ring

private theorem halve (χ : Phase ℂ) (d : ℂ) (u : F) :
    literal χ d u = (1/2 : ℂ) • literal χ (2*d) u := by
  apply Matrix.ext
  intro a b
  rw [Matrix.smul_apply, smul_eq_mul]
  change d * χ.val (u * rect a b) = (1/2 : ℂ) * (2*d * χ.val (u * rect a b))
  ring

theorem normalized_restriction (χ : Phase ℂ) (hn : χ.val 1 ≠ 1)
    (d : ℂ) (hd : 10*d = 1) {u v : F} (hu : u*v = 1) :
    Intertwines (genericSite χ) (literal χ d u) (normalized (1/2) (χ.val v)) := by
  intro x
  have e := (restrictions χ hn d hd hu x).1
  rw [halve, Matrix.smul_mulVec, e, normalized, Matrix.smul_mulVec, scalar_site]

theorem literal_noncommutation (χ : Phase ℂ) (pr : IsPrimitiveRoot (χ.val 1) 5)
    (d : ℂ) (hd : 10*d = 1) (unitB : IsUnit (literal χ d 2).det) :
    let A := literal χ d 1
    let B := literal χ d 2
    A^10 * (B*A^10*B⁻¹) ≠ (B*A^10*B⁻¹) * A^10 := by
  have hn : χ.val 1 ≠ 1 := pr.ne_one (by decide)
  have e := normalized_restriction χ hn d hd (u := 1) (v := 1) (by decide)
  have f := normalized_restriction χ hn d hd (u := 2) (v := 3) (by decide)
  have third : χ.val 3 = (χ.val 1)^3 := by
    rw [show (3 : F) = 1+1+1 by decide, χ.add, χ.add]
    ring
  rw [third] at f
  exact transfer_generic (χ.val 1) pr (site_injective χ) e f unitB

theorem literal_at_root (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)
    (unitB : IsUnit (literal (powers ζ hζ.pow_eq_one) (10 : ℂ)⁻¹ 2).det) :
    let χ := powers ζ hζ.pow_eq_one
    let d := (10 : ℂ)⁻¹
    let A := literal χ d 1
    let B := literal χ d 2
    A^10 * (B*A^10*B⁻¹) ≠ (B*A^10*B⁻¹) * A^10 := by
  exact literal_noncommutation (powers ζ hζ.pow_eq_one)
    (by rw [powers_one]; exact hζ) (10 : ℂ)⁻¹ (by ring) unitB

end BHT4Block
