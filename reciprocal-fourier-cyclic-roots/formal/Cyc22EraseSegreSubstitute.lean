module

public import Cyc22EraseSegreRaw

public section

/- The universal map into any regular, normalized moving family.
   Do not divide by the radial slot in a special algebra. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane
open scoped BigOperators Classical

variable {R T : Type} [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]
variable {q : ℂ} {d : Plane} {m : SegreFamily q T}

/-- Assignment of plane letters from a Segre family. -/
@[expose] def slots (m : SegreFamily q T) : Letter → T
  | .param => m.s
  | .radial => m.g
  | .time i j => m.F i j
  | .freq i j => m.H i j

theorem all_rows (mu : d.μ = m.μ) (nu : d.ν = m.ν)
    (ref : reference m.F d.coeff = 1) (r : Test) : d.row q (slots m) r = 0 := by
  cases r with
  | normalize => exact sub_eq_zero.mpr ref
  | time i => rw [row,slots,slots,slots,mu,m.time,sub_self]
  | freq j =>
    rw [row,nu]
    exact sub_eq_zero.mpr (m.freq j)
  | annihilate i l => exact m.annihilate i l
  | minor L I i j => exact sub_eq_zero.mpr (m.minor L I i j)
  | mixed L I i j => exact sub_eq_zero.mpr (m.mixed L I i j)

theorem raw_map (mu : d.μ = m.μ) (nu : d.ν = m.ν)
    (ref : reference m.F d.coeff = 1) :
    ∃ B : d.Raw q →ₐ[ℂ] T, ∀ a, B (d.letters q a) = slots m a := by
  let E : Words →ₐ[ℂ] T := MvPolynomial.aeval (slots m)
  have read (a : Letter) : E (MvPolynomial.X a) = slots m a := by
    unfold E
    rw [MvPolynomial.aeval_X]
  have rel : d.relations q ≤ RingHom.ker E.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨r,rfl⟩
    change E (d.row q MvPolynomial.X r) = 0
    rw [map_row,show E ∘ MvPolynomial.X = slots m from funext read]
    exact all_rows mu nu ref r
  exact ⟨Ideal.Quotient.liftₐ (R₁ := ℂ) (d.relations q) E (fun _ h => rel h),read⟩

theorem kill_torsion (B : R →ₐ[ℂ] T) (g : R) (reg : RegularAt (B g)) :
    ∃ ψ : Closure g →ₐ[ℂ] T, ∀ x, ψ (toClosure g x) = B x := by
  have cancel (n : ℕ) (x : T) (e : B g ^ n * x = 0) : x = 0 := by
    induction n with
    | zero => simpa only [pow_zero,one_mul] using e
    | succ n ih =>
      rw [pow_succ',mul_assoc] at e
      exact ih (reg _ e)
  have kernel (x : R) (hx : x ∈ away g) : B x = 0 := by
    obtain ⟨n,e⟩ := hx
    apply cancel n
    rw [← map_pow,← map_mul,e,map_zero]
  exact ⟨Ideal.Quotient.liftₐ (R₁ := ℂ) (away g) B kernel,fun _ => rfl⟩

theorem after_values (mu : d.μ = m.μ) (nu : d.ν = m.ν)
    (ref : reference m.F d.coeff = 1) (reg : RegularAt m.g) :
    ∃ θ : Closure (d.family q).g →ₐ[ℂ] T,
      θ (d.moving q).s = m.s ∧ θ (d.moving q).g = m.g ∧
      ∀ i j, θ ((d.moving q).F i j) = m.F i j := by
  obtain ⟨B,read⟩ := raw_map mu nu ref
  have bg : B (d.family q).g = m.g := read .radial
  obtain ⟨θ,lifted⟩ := kill_torsion B (d.family q).g (by rw [bg]; exact reg)
  refine ⟨θ,(lifted _).trans (read .param),(lifted _).trans bg,?_⟩
  intro i j
  exact (lifted _).trans (read (.time i j))

theorem evaluate_zero (p : R →ₐ[ℂ] T) (s : R) (hz : p s = 0) :
    ∃ t : Fibre s →ₐ[ℂ] T, ∀ a, t (specialize s a) = p a := by
  have kernel (x : R) (hx : x ∈ parameterIdeal s) : p x = 0 := by
    obtain ⟨a,e⟩ := multiple_of_zero s x ((special_zero _ _).mpr hx)
    rw [e,map_mul,hz,zero_mul]
  exact ⟨Ideal.Quotient.liftₐ (R₁ := ℂ) (parameterIdeal s) p kernel,fun _ => rfl⟩

theorem read_special (mu : d.μ = m.μ) (nu : d.ν = m.ν)
    (ref : reference m.F d.coeff = 1) (reg : RegularAt m.g)
    (t : T →ₐ[ℂ] R) (hz : t m.s = 0) :
    ∃ p : d.Special q →ₐ[ℂ] R, ∀ i j, p (d.F q i j) = t (m.F i j) := by
  obtain ⟨θ,s,_,rows⟩ := after_values mu nu ref reg
  have e : (t.comp θ) (d.moving q).s = 0 := (congrArg t s).trans hz
  obtain ⟨p,read⟩ := evaluate_zero _ _ e
  exact ⟨p,fun i j => (read _).trans (congrArg t (rows i j))⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane
end
