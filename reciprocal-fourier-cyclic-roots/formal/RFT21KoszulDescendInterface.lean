module

public import RFT21KoszulRelativeInterface

public section

/- Exactness descends one actual regular element at a time. The
   assumption is a regular auxiliary list represented by the equations,
   not a dimension, endpoint cardinality, or syzygy assumption. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Koszul

variable {R : Type*} [CommRing R] {n k r : ℕ} {J : Ideal R}

/-- Cycles at or above the degree threshold are boundaries modulo the given ideal. -/
@[expose] def Fills (f : Fin n → R) (J : Ideal R) (k : ℕ) : Prop :=
  ∀ z : Chain R n, Above k z → Inside J (diff f z) →
    ∃ t : Chain R n, Above (k+1) t ∧ Inside J (z - diff f t)

theorem descend (f a : Fin n → R) (g : R) (rep : dot f a = g)
    (reg : RegularAt J g) (later : Fills f (enlarge J g) (k+1)) : Fills f J k := by
  intro z bound cycle
  have eq := contraction f a z
  rw [rep] at eq
  have rem := Inside.homotopy a _ cycle
  have lifted : Inside (enlarge J g) (diff f (hom a z)) := by
    intro i
    apply (enlarge_iff J g _).mpr
    refine ⟨z i,?_⟩
    have h : diff f (hom a z) i + hom a (diff f z) i = g * z i := congrFun eq i
    rw [← h,show diff f (hom a z) i - (diff f (hom a z) i + hom a (diff f z) i) =
      -hom a (diff f z) i by ring]
    exact J.neg_mem (rem i)
  obtain ⟨v,hv,hz⟩ := later (hom a z) (hom_above a z bound) lifted
  obtain ⟨t,ht,hr⟩ := choose_lift hz (minus (hom_above a z bound) (diff_above f v hv))
  have deriv := Inside.boundary f _ hr
  rw [map_sub,map_sub,square,sub_zero,map_smul] at deriv
  have identities : diff f (hom a z) - g • diff f t + hom a (diff f z) =
      g • (z - diff f t) := by
    rw [smul_sub,← eq]
    funext i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have multiple := Inside.plus deriv rem
  rw [identities] at multiple
  exact ⟨t,ht,fun i => reg _ (multiple i)⟩

/-- Sequence of generator combinations regular modulo the successively enlarged ideals. -/
inductive Witness (f : Fin n → R) : Ideal R → ℕ → Prop where
  | nil (J : Ideal R) : Witness f J 0
  | step {J : Ideal R} {r : ℕ} (g : R) (a : Fin n → R) (rep : dot f a = g)
      (reg : RegularAt J g) (rest : Witness f (enlarge J g) r) : Witness f J (r+1)

theorem fill_of_depth {f : Fin n → R} (w : Witness f J r)
    (deep : n < k+r) : Fills f J k := by
  induction w generalizing k with
  | nil I =>
    intro z hz _
    have vanish := beyond hz deep
    refine ⟨0,empty _,?_⟩
    rw [vanish,map_zero,sub_zero]
    exact fun _ => I.zero_mem
  | step g a rep reg _ ih =>
    refine descend f a g rep reg (ih (k:=k+1) ?_)
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using deep

theorem degree_one {f : Fin n → R} (w : Witness f J n) : Fills f J 1 :=
  fill_of_depth w (by rw [Nat.add_comm]; exact Nat.lt_succ_self _)

end Koszul
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
