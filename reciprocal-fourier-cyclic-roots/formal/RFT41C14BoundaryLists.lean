module

public import RFT41C14BoundarySigned

public section

/- Enumerate only an actual layer or a subset of that layer.
   Arbitrary enumerations leave the nonzero tests unchanged. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Paired
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Prime
open Polynomial
open scoped Classical

variable {n m k : ℕ} {q : ℂ}

/-- Enumeration without repetition of the prescribed residue set. -/
@[expose] def list (I : Layer) {k : ℕ} (eq : I.card = k) : Cut k :=
  let e : Fin k ≃ ↥I := (Fintype.equivFinOfCardEq ((Fintype.card_coe I).trans eq)).symm
  ⟨fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h)⟩

theorem choose (I : Layer) (h : k ≤ I.card) :
    ∃ C : Cut k, ∀ i, C.key i ∈ I := by
  obtain ⟨J,_,sub,num⟩ := Finset.exists_subsuperset_card_eq
    (Finset.empty_subset I) (by simp) h
  let e : Fin k ≃ ↥J := (Fintype.equivFinOfCardEq ((Fintype.card_coe J).trans num)).symm
  exact ⟨list J num,fun i => sub (e i).property⟩

/-- Values of the vector in the chosen order of the residues. -/
@[expose] def entries (I : Layer) (x : Slice) (i : Fin I.card) : ℂ :=
  x ((list I rfl).key i)

theorem indexed (q : ℂ) (I : Layer) (x : Slice)
    (hide : ∀ j, j ∉ I → x j = 0) (t : K) :
    evalRow q (list I rfl) (entries I x) t = image q x t := by
  let e : Fin I.card ≃ ↥I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  rw [narrow q I x hide]
  unfold evalRow
  apply Fintype.sum_equiv e
  intro i
  change (-q)^((e i).val.val*t.val) * x (e i).val =
    (-q)^(t.val*(e i).val.val) * x (e i).val
  rw [Nat.mul_comm]

theorem restore (I : Layer) (x : Slice) (hide : ∀ j, j ∉ I → x j = 0)
    (z : entries I x = 0) : x = 0 := by
  let e : Fin I.card ≃ ↥I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  funext t
  by_cases m : t ∈ I
  · obtain ⟨i,hi⟩ := e.surjective ⟨t,m⟩
    have h : x (e i).val = 0 := congrFun z i
    rw [hi] at h
    exact h
  · exact hide t m

theorem enough (hq : IsPrimitiveRoot q 14) (I J P Q : Layer) (x y : Slice)
    (short : J.card ≤ I.card) (b : I.card ≤ P.card) (s : J.card ≤ Q.card)
    (hx : ∀ j, j ∉ I → x j = 0) (hy : ∀ j, j ∉ J → y j = 0)
    (p : ∀ t ∈ P, image q x t + image q y t = 0)
    (r : ∀ t ∈ Q, image q x t - image q y t = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨C,hC⟩ := choose P b
  obtain ⟨D,hD⟩ := choose Q s
  have dead := vanish hq short (list I rfl) (list J rfl) C D (entries I x) (entries J y)
    (fun i => by rw [indexed q I x hx,indexed q J y hy]; exact p _ (hC i))
    (fun i => by rw [indexed q I x hx,indexed q J y hy]; exact r _ (hD i))
  exact ⟨restore I x hx dead.1,restore J y hy dead.2⟩

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Paired
