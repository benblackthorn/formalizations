module

public import RFT41C14SafeSelect

public section

/- Turn a support exclusion over ℂ into a labelled relation valid
   even in the moving algebra, where nilpotents may be present. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Support
open scoped Classical
open Minor

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {V : Submodule ℂ (ι → ℂ)} {H : Finset ι}
variable {R : Type*} [CommRing R] [Algebra ℂ R] {x d : ι → R}

theorem letter (lin : LinearRows V x d) (no : ¬ Full V H) :
    ∃ i ∈ H, ∃ c : ι → ℂ, (∀ j ∈ H, c j = 0) ∧ x i = ∑ j, c j • x j := by
  obtain ⟨i,hi,kill⟩ := missing no
  let f : V →ₗ[ℂ] ℂ := (LinearMap.proj i).comp V.subtype
  obtain ⟨a,ha,hf⟩ := factors Hᶜ f
    (fun v h => kill v (fun j n => h j (Finset.mem_compl.mpr n)))
  refine ⟨i,hi,a,fun j hj => ha j (fun m => Finset.mem_compl.mp m hj),?_⟩
  have law : off V (spike i - a) := by
    intro v
    have u : (∑ j, spike i j * v.val j) = v.val i := Interval.spike_value i v.val
    simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,u,sub_eq_zero]
    exact hf v
  have rel := lin.left _ law
  simp only [Pi.sub_apply,sub_smul,Finset.sum_sub_distrib,
    sub_eq_zero] at rel
  simpa [spike,Cap.pulse, ite_smul] using rel

variable {A : Type*} [CommRing A]
/-- The given element admits a multiplicative left inverse. -/
@[expose] def UnitAt (u : A) : Prop := ∃ a : A, a * u = 1

/-- Unit weights and invertible subsums whenever complementary supports occur. -/
structure Safe (V : Submodule ℂ (ι → ℂ)) (w : ι → A) : Prop where
  single : ∀ i, UnitAt (w i)
  split : ∀ H : Finset ι, H.Nonempty → H ≠ Finset.univ →
    UnitAt (∑ i ∈ H, w i) ∨ ¬ (Full V H ∧ Full (dual V) Hᶜ)

theorem other {H : Finset ι} (hn : H.Nonempty) (hp : H ≠ Finset.univ) :
    Hᶜ.Nonempty ∧ Hᶜ ≠ Finset.univ := by
  constructor
  · by_contra empty
    apply hp
    ext i
    refine ⟨fun _ => Finset.mem_univ _,?_⟩
    intro _
    exact Classical.byContradiction fun n => empty ⟨i,Finset.mem_compl.mpr n⟩
  · intro eq
    obtain ⟨i,hi⟩ := hn
    exact Finset.mem_compl.mp (show i ∈ Hᶜ from eq.symm ▸ Finset.mem_univ i) hi

theorem flip_safe {w : ι → A} (h : Safe V w) (total : ∑ i, w i = 0) :
    Safe (dual V) w := by
  refine ⟨h.single,?_⟩
  intro H hn hp
  obtain ⟨a,b⟩ := other hn hp
  rcases h.split _ a b with u | n
  · left
    obtain ⟨r,hr⟩ := u
    have z := split_charge w H
    rw [total] at z
    have neg : (∑ i ∈ H, w i) = -(∑ i ∈ Hᶜ, w i) := by
      rw [← zero_sub]
      exact eq_sub_iff_add_eq.mpr z.symm
    exact ⟨-r,by rw [neg,neg_mul_neg,hr]⟩
  · right
    rw [double]
    rw [show (Hᶜ)ᶜ = H by ext; simp] at n
    exact fun bad => n ⟨bad.2,bad.1⟩

end Deletion.Support
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
