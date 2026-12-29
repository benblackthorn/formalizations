module

public import RFT41C14FourKeys
public import RFT41C14ThroughPure
public import RFT41C14CRT

public section

/- A literal rank/relation equivalence on any two labelled shores. No liveness, line uniqueness
or deficiency-one assumption on a witness. The first layer on the right may be either bit. -/
open RF.T41.Fourteen.Newton.JZero renaming spin → paritySign
open RF.T41.Fourteen.PhysicalLength renaming Key → G

noncomputable section
namespace RF.T41.Fourteen.Rows.Four
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open scoped Classical

/-- Reconstruct a mask from the residue sets of its two parity layers. -/
@[expose] def glue (e : Bool) (X Y : Finset I) : Side :=
  Finset.univ.filter (fun i => if bit i=e then key i ∈ X else key i ∈ Y)

theorem glue_bit (e : Bool) (X Y : Finset I) : keys (glue e X Y) e = X := by
  ext i
  simp [keys,glue,addr_bit,addr_key]

theorem glue_other (e : Bool) (X Y : Finset I) : keys (glue e X Y) (!e) = Y := by
  ext i
  cases e <;> simp [keys,glue,addr_bit,addr_key]

theorem glue_back (e : Bool) (U : Side) : glue e (keys U e) (keys U (!e))=U := by
  ext i
  have eq (b : Bool) (h : bit i=b) : key i ∈ keys U b ↔ i ∈ U := by
    rw [mem_keys,← h,addr_back]
  rw [glue,Finset.mem_filter]
  by_cases h : bit i=e
  · rw [ite_eq_left h,eq _ h]
    simp
  · have h' := (by decide : ∀ a b : Bool, a≠b → a= !b) _ _ h
    rw [ite_eq_right h,eq _ h']
    simp

/-- Bijection between masks and ordered pairs of residue subsets. -/
@[expose] def sideEquiv (e : Bool) : Side ≃ Finset I × Finset I where
  toFun U := (keys U e,keys U (!e))
  invFun p := glue e p.1 p.2
  left_inv U := glue_back e U
  right_inv := by rintro ⟨X,Y⟩; simp [glue_bit,glue_other]

theorem key_sum (U : Side) (e : Bool) :
    (keys U e).card + (keys U (!e)).card = U.card := by
  rw [keys_card,keys_card,width_sum]

theorem glue_sum (e : Bool) (X Y : Finset I) :
    (glue e X Y).card = X.card+Y.card := by
  rw [← key_sum (glue e X Y) e,glue_bit,glue_other]

/-- The transpose is literal, not conjugate. A supported relation may
have additional zero coordinates anywhere within U. -/
theorem actual_relation (q : ℂ) (U V : Side) :
    actual q (U,V) < U.card ↔ ∃ h : G → ℂ, (∀ i, i ∉ U → h i=0) ∧
      (∃ i, h i≠0) ∧ ∀ j ∈ V, transform q h j=0 := by
  constructor
  · intro loss
    rw [actual_swap] at loss
    let M := physical q V U
    change M.rank < U.card at loss
    have nz : ∃ v : ↥U → ℂ, v ∈ LinearMap.ker M.mulVecLin ∧ ∃ i, v i≠0 := by
      by_contra bad
      have bot : LinearMap.ker M.mulVecLin = ⊥ := by
        apply bot_unique
        intro v hv
        have vz : v=0 := by
          funext i
          by_contra ne
          exact bad ⟨v,hv,i,ne⟩
        rw [vz]
        exact Submodule.zero_mem _
      have hr := M.finrank_range_mulVecLin.symm
      have r := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      rw [← hr,bot,Module.finrank_pi,Fintype.card_coe] at r
      exact (ne_of_lt loss) (by simpa using r)
    obtain ⟨v,hv,i,vi⟩ := nz
    let h := fun j : G => if hj : j ∈ U then v ⟨j,hj⟩ else 0
    have off (j : G) (hj : j ∉ U) : h j=0 := by simp [h,hj]
    have on (a : ↥U) : h a.val = v a := by simp [h,a.property]
    refine ⟨h,off,⟨i.val,by rw [on]; exact vi⟩,?_⟩
    intro j hj
    let b : ↥V := ⟨j,hj⟩
    let f := fun a : G => phase q j a*h a
    have ker := LinearMap.mem_ker.mp hv
    rw [Matrix.mulVecLin_apply] at ker
    calc
      _ = ∑ a ∈ U, f a := by
        symm
        exact Finset.sum_subset (Finset.subset_univ U) (by
          intro a _ ha
          dsimp only [f]
          rw [off a ha,mul_zero])
      _ = ∑ a : ↥U, f a.val :=
        Finset.sum_subtype U (p := fun a => a ∈ U) (fun _ => Iff.rfl) f
      _ = ∑ a : ↥U, M b a*v a := by
        refine Finset.sum_congr rfl ?_
        intro a _
        dsimp only [f]
        rw [on]; rfl
      _ = 0 := congrFun ker b
  · rintro ⟨h,off,⟨i,hi⟩,van⟩
    by_contra! full
    exact hi (forced_zero q U V h off van full i)

/-- Nontrivial pair of partial Fourier sums whose sum and difference vanish as prescribed. -/
@[expose] def Signed (ψ : ℂ) (X Y M N : Finset I) : Prop :=
  ∃ f g : I → ℂ,
    ((∃ i ∈ X, f i≠0) ∨ (∃ i ∈ Y, g i≠0)) ∧
    (∀ t ∈ M, rowSum ψ X f t + rowSum ψ Y g t=0) ∧
    (∀ t ∈ N, rowSum ψ X f t - rowSum ψ Y g t=0)

private def coeff (e b : Bool) (h : G → ℂ) (i : I) :=
  paritySign (b && e) * h (addr b i)

private theorem layer_pair {q : ℂ} (hq : IsPrimitiveRoot q 14)
    {U : Side} {h : G → ℂ} (off : ∀ i, i ∉ U → h i=0) (e : Bool) (t : I) :
    transform q h (addr e t) =
      rowSum (-q) (keys U false) (coeff e false h) t +
      rowSum (-q) (keys U true) (coeff e true h) t ∧
    transform q h (addr (!e) t) =
      rowSum (-q) (keys U false) (coeff e false h) t -
      rowSum (-q) (keys U true) (coeff e true h) t := by
  have change_bit (b : Bool) :
      rowSum (-q) (keys U b) (coeff e b h) t =
        paritySign (b && e) * band (-q) h b t := by
    rw [rowSum,band,Finset.mul_sum]
    calc
      _ = ∑ i : I, coeff e b h i * wave (-q) (i*t) :=
        Finset.sum_subset (Finset.subset_univ _) (by
          intro i _ hi
          have dead : addr b i ∉ U := fun a => hi (mem_keys.mpr a)
          simp [coeff,off _ dead])
      _ = _ := by
        refine Finset.sum_congr rfl ?_
        intro i _
        unfold coeff
        ring
  rw [change_bit,change_bit,slots hq h false,slots hq h false]
  cases e <;> constructor <;> simp [paritySign,sub_eq_add_neg]

/-- No bit tie is quotiented. For the false row bit the coefficient
is unchanged; for the true row bit absorb precisely (-1)^e, with e
the first column bit. Inversion of the gauge uses the same sign. -/
theorem signed_iff {q : ℂ} (hq : IsPrimitiveRoot q 14) (U V : Side) (e : Bool) :
    actual q (U,V) < U.card ↔
      Signed (-q) (keys U false) (keys U true) (keys V e) (keys V (!e)) := by
  rw [actual_relation]
  constructor
  · rintro ⟨h,off,⟨i,hi⟩,van⟩
    refine ⟨coeff e false h,coeff e true h,?_,?_,?_⟩
    · have hiU : i ∈ U := by by_contra no; exact hi (off i no)
      have mem : key i ∈ keys U (bit i) := mem_keys.mpr (by rw [addr_back]; exact hiU)
      have n : coeff e (bit i) h (key i) ≠ 0 := by
        rw [coeff,addr_back]
        exact mul_ne_zero (by cases (bit i && e) <;> simp [paritySign]) hi
      cases hb : bit i
      · rw [hb] at mem n
        exact Or.inl ⟨key i,mem,n⟩
      · rw [hb] at mem n
        exact Or.inr ⟨key i,mem,n⟩
    · intro t ht
      rw [← (layer_pair hq off e t).1]
      exact van _ (mem_keys.mp ht)
    · intro t ht
      rw [← (layer_pair hq off e t).2]
      exact van _ (mem_keys.mp ht)
  · rintro ⟨f,g,nz,pos,neg⟩
    let h := fun i : G =>
      if i ∈ U then (if bit i then paritySign e * g (key i) else f (key i)) else 0
    have off (i : G) (hi : i ∉ U) : h i=0 := by simp [h,hi]
    have cf (i : I) (hi : i ∈ keys U false) : coeff e false h i=f i := by
      simp [coeff,h,mem_keys.mp hi,addr_bit,addr_key,paritySign]
    have cg (i : I) (hi : i ∈ keys U true) : coeff e true h i=g i := by
      cases e <;> simp [coeff,h,mem_keys.mp hi,addr_bit,addr_key,paritySign]
    have F (t : I) : rowSum (-q) (keys U false) (coeff e false h) t =
        rowSum (-q) (keys U false) f t := by
      exact Finset.sum_congr rfl fun i hi => by rw [cf i hi]
    have H (t : I) : rowSum (-q) (keys U true) (coeff e true h) t =
        rowSum (-q) (keys U true) g t := by
      exact Finset.sum_congr rfl fun i hi => by rw [cg i hi]
    refine ⟨h,off,?_,?_⟩
    · rcases nz with ⟨i,hi,ne⟩|⟨i,hi,ne⟩
      · exact ⟨addr false i,fun z => ne (by rw [← cf i hi,coeff,z,mul_zero])⟩
      · exact ⟨addr true i,fun z => ne (by rw [← cg i hi,coeff,z,mul_zero])⟩
    · intro j hj
      by_cases a : bit j=e
      · have mem : key j ∈ keys V e := mem_keys.mpr (by rw [← a,addr_back]; exact hj)
        have z := (layer_pair hq off e (key j)).1
        rw [F,H,pos _ mem] at z
        rw [← a,addr_back] at z
        exact z
      · have b := (by decide : ∀ a b : Bool, a≠b → a= !b) _ _ a
        have mem : key j ∈ keys V (!e) := mem_keys.mpr (by rw [← b,addr_back]; exact hj)
        have z := (layer_pair hq off e (key j)).2
        rw [F,H,neg _ mem] at z
        rw [← b,addr_back] at z
        exact z

end RF.T41.Fourteen.Rows.Four
