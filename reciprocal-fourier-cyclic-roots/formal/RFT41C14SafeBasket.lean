module

public import RFT41C14SafeReduce

public section

/- Use the original two-sided monomial box. A and R may both have
   zero divisors. The second descent uses the complementary support. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Support
open scoped Classical
open Minor

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Exponents
variable {A R : Type*} [CommRing A] [CommRing R]
variable [Algebra ℂ A] [Algebra ℂ R] [Algebra A R] [IsScalarTower ℂ A R]
variable {V : Submodule ℂ (ι → ℂ)} {o : ι} {w : ι → A} {x d : ι → R}

theorem products (ok : Safe V w) (total : ∑ i, w i = 0) (graph : Graph V o w x d)
    (a b : ι → ℕ) : letters x a * letters d b ∈ bounded A x d := by
  change letters d b ∈ boxLeftPre (bounded A x d) (letters x a)
  have mark : d o = algebraMap A R (w o) := by
    have h := graph.rows o
    rwa [graph.anchor,one_mul] at h
  refine reduce_all (o:=o) (flip_safe ok total) (flip graph.linear)
    (fun i => (mul_comm _ _).trans (graph.rows i)) ⟨w o,mark⟩ _ ?_ b
  intro g hg
  change letters x a * letters d g ∈ bounded A x d
  rw [mul_comm]
  change letters x a ∈ boxLeftPre (bounded A x d) (letters d g)
  refine reduce_all (o:=o) ok graph.linear graph.rows
    ⟨1,graph.anchor.trans (map_one _).symm⟩ _ ?_ a
  intro f hf
  change letters d g * letters x f ∈ bounded A x d
  rw [mul_comm]
  let l : Grid ι := fun i => ⟨f i,Nat.lt_succ_of_le (hf i)⟩
  let r : Grid ι := fun i => ⟨g i,Nat.lt_succ_of_le (hg i)⟩
  exact Submodule.subset_span (s := Set.range (sample x d)) ⟨(l,r),rfl⟩

theorem has_one (ok : Safe V w) (total : ∑ i, w i = 0) (graph : Graph V o w x d) :
    (1 : R) ∈ bounded A x d := by
  simpa [letters] using products ok total graph (fun _ => 0) (fun _ => 0)

theorem stable (ok : Safe V w) (total : ∑ i, w i = 0) (graph : Graph V o w x d)
    (i : ι ⊕ ι) (u : R) (hu : u ∈ bounded A x d) :
    Sum.elim x d i * u ∈ bounded A x d := by
  unfold bounded at hu
  refine Submodule.span_induction
    (p := fun v _ => Sum.elim x d i * v ∈ bounded A x d) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨g,rfl⟩
    let a : ι → ℕ := fun j => (g.1 j).val
    let b : ι → ℕ := fun j => (g.2 j).val
    cases i with
    | inl j =>
      change x j * (letters x a * letters d b) ∈ bounded A x d
      rw [← mul_assoc,mul_comm (x j),← letters_raise]
      exact products ok total graph _ _
    | inr j =>
      change d j * (letters x a * letters d b) ∈ bounded A x d
      rw [mul_comm (d j),mul_assoc,← letters_raise]
      exact products ok total graph _ _
  · rw [mul_zero]
    exact (bounded A x d).zero_mem
  · intro a b _ _ ha hb
    rw [mul_add]
    exact (bounded A x d).add_mem ha hb
  · intro c a _ ha
    rw [mul_smul_comm]
    exact (bounded A x d).smul_mem c ha

end Deletion.Support
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
