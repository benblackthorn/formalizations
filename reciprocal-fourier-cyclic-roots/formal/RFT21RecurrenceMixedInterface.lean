module

public import RFT21RecurrencePackInterface

public section

/- Exactly one linear row per old address. Applying a scalar
   annihilator kills both packed V components. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Recurrence
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {V : Submodule ℂ (ι → ℂ)} (P : Packing V)
variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Bilinear evaluation of a coefficient vector against a family. -/
@[expose] def test {κ : Type} [Fintype κ] (c : κ → ℂ) (x : κ → R) := ∑ j, c j • x j

/-- Coordinate of a linear combination of the chosen vectors. -/
@[expose] def image {κ : Type} [Fintype κ] (b : κ → V) (x : κ → R) (i : ι) :=
  ∑ j, (b j).val i • x j

/-- Dual family evaluated against one basis vector. -/
@[expose] def inner (d : ι → R) (k : Ix V) := test (P.b k).val d

/-- Primal projection error plus the basis expansion of the dual evaluations. -/
@[expose] def mixed (x d : ι → R) (i : ι) :=
  x i - image P.p x i + image P.b (inner P d) i

omit [DecidableEq ι] in
theorem transpose {κ : Type} [Fintype κ] (b : κ → V) (x : κ → R) (c : ι → ℂ) :
    test c (image b x) = ∑ k, (∑ i, c i * (b k).val i) • x k := by
  simp only [test,image,Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm]

omit [DecidableEq ι] in
theorem away {κ : Type} [Fintype κ] (b : κ → V) (x : κ → R)
    (c : ι → ℂ) (h : off V c) : test c (image b x) = 0 := by
  rw [transpose]
  exact Finset.sum_eq_zero fun k _ => by rw [h (b k),zero_smul]

theorem from_left {x : ι → R} (h : ∀ c, off V c → test c x = 0) :
    x = image P.p x := by
  funext i
  have a := h _ (annihilator P.p P.proj i)
  simp only [test,remainder,sub_smul,Finset.sum_sub_distrib,sub_eq_zero] at a
  rw [Finset.sum_eq_single_of_mem (f:=fun j => spike j i • x j)
    i (Finset.mem_univ _) (fun j _ hj => by simp [spike,Cap.pulse,Ne.symm hj])] at a
  simpa [image,spike,Cap.pulse] using a

omit [DecidableEq ι] in
theorem unpack (y : Ix V → R) (h : ∀ i, image P.b y i = 0) (j : Ix V) :
    y j = 0 := by
  have a := transpose P.b y (fun i => P.read j (P.p i))
  have zero : test (fun i => P.read j (P.p i)) (image P.b y) = 0 := by
    simp only [test,h,smul_zero,Finset.sum_const_zero]
  rw [zero] at a
  have b : (∑ k, P.read j (P.b k) • y k) = 0 := by
    simpa only [read_vector P] using a.symm
  rw [Finset.sum_eq_single_of_mem (f:=fun k => P.read j (P.b k) • y k)
    j (Finset.mem_univ _) (fun k _ hk => by rw [P.coord,ite_eq_right hk,zero_smul]),
    P.coord,ite_eq_left rfl,one_smul] at b
  exact b

omit [DecidableEq ι] in
theorem from_right {d : ι → R} (h : ∀ j, inner P d j = 0) (v : V) :
    test v.val d = 0 := by
  obtain ⟨a,rfl⟩ := P.expand v
  simp only [test,expand_at,Finset.sum_smul,← smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  rw [← Finset.smul_sum]
  exact (congrArg (fun z : R => a k • z) (h k)).trans (smul_zero _)

end Deletion.Recurrence
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
