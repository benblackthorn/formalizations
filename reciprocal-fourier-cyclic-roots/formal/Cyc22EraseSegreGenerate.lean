module

public import Cyc22EraseSegreRead

public section

/- One affine common chart with section λ(F)=1 and literal Segre
   coordinates. The overlap algebra need not itself be finite. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
open scoped BigOperators Classical

variable {S T : Type} [CommRing S] [Algebra ℂ S] [CommRing T] [Algebra ℂ T]

/-- Polynomial evaluation at the entries of the first Segre matrix. -/
@[expose] def segreMap (F : G → G → S) : MvPolynomial (G × G) ℂ →ₐ[ℂ] S :=
  MvPolynomial.aeval (fun z : G × G => F z.1 z.2)

/-- Reference linear combination of the entries of the Segre array. -/
@[expose] def reference (F : G → G → S) (coeff : G × G → ℂ) : S :=
  ∑ z : G × G, algebraMap ℂ S (coeff z) * F z.1 z.2

theorem on_reference {F : G → G → S} {coeff : G × G → ℂ}
    (section_one : reference F coeff = 1)
    {ρ σ : S →ₐ[ℂ] T} {B C : T}
    (same : ∀ i j, B * ρ (F i j) = C * σ (F i j)) : B = C := by
  have compare : B * ρ (reference F coeff) = C * σ (reference F coeff) := by
    unfold reference
    rw [map_sum,map_sum,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [map_mul,map_mul,ρ.commutes,σ.commutes]
    calc
      _ = algebraMap ℂ T (coeff z) * (B * ρ (F z.1 z.2)) := by ring
      _ = _ := by rw [same]; ring
  rwa [section_one,map_one,map_one,mul_one,mul_one] at compare

theorem on_all {F : G → G → S} (gen : Function.Surjective (segreMap F))
    {ρ σ : S →ₐ[ℂ] T} {B : T}
    (same : ∀ i j, B * ρ (F i j) = B * σ (F i j)) (x : S) :
    B * ρ x = B * σ x := by
  obtain ⟨f,rfl⟩ := gen x
  induction f using MvPolynomial.induction_on with
  | C b =>
    change B * ρ (segreMap F (algebraMap ℂ _ b)) =
      B * σ (segreMap F (algebraMap ℂ _ b))
    rw [(segreMap F).commutes,ρ.commutes,σ.commutes]
  | add f g hf hg =>
    rw [map_add,map_add,map_add,mul_add,mul_add,hf,hg]
  | mul_X f z hf =>
    have at_z : segreMap F (MvPolynomial.X z) = F z.1 z.2 := by simp [segreMap]
    rw [map_mul,at_z,map_mul,map_mul]
    calc
      _ = (B * ρ (F z.1 z.2)) * ρ (segreMap F f) := by ring
      _ = (B * σ (F z.1 z.2)) * ρ (segreMap F f) := by rw [same]
      _ = (B * ρ (segreMap F f)) * σ (F z.1 z.2) := by ring
      _ = _ := by rw [hf]; ring

theorem denominator_nonzero {d : S} {ρ : S →ₐ[ℂ] T} {p : S →ₐ[ℂ] ℂ}
    {t : T →ₐ[ℂ] ℂ} (loc : Principal ρ d) (mark : ∀ x, t (ρ x) = p x) :
    p d ≠ 0 := by
  obtain ⟨u,hu⟩ := loc.unit
  intro hz
  have e := congrArg t hu
  rw [map_mul,mark,hz,mul_zero,map_one] at e
  exact zero_ne_one e

theorem descend_selector {d : S} {ρ : S →ₐ[ℂ] T} {p : S →ₐ[ℂ] ℂ}
    {t : T →ₐ[ℂ] ℂ} (loc : Principal ρ d) (mark : ∀ x, t (ρ x) = p x)
    {B : T} (good : t B ≠ 0) (scalar : ∀ x, B * ρ x = B * algebraMap ℂ T (p x))
    (x : S) (hx : p x = 0) : ∃ a : S, p a ≠ 0 ∧ a*x = 0 := by
  have nd := denominator_nonzero loc mark
  obtain ⟨a,n,ha⟩ := loc.denominator B
  have na : p a ≠ 0 := by
    rw [← mark a,ha,map_mul,map_pow,mark d]
    exact mul_ne_zero (pow_ne_zero n nd) good
  have kill : ρ (a*x) = 0 := by
    rw [map_mul,ha,mul_assoc,scalar x,hx,map_zero,mul_zero,mul_zero]
  obtain ⟨m,hm⟩ := loc.clear _ kill
  exact ⟨d^m*a,by rw [map_mul,map_pow]; exact mul_ne_zero (pow_ne_zero m nd) na,
    by rw [mul_assoc]; exact hm⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
