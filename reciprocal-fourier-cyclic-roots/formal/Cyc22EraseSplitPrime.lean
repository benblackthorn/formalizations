module

public import Cyc22EraseSplitPure
public import Cyc22EraseFlagsKernel
public import Cyc22ElevenNodes
public import Cyc22ElevenPrimitiveInterface

public section

/- Apply the already labelled prime-eleven square theorem to a
   signal supported in S and zeros on any Z of size at least |S|. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
open scoped BigOperators Classical

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

theorem on_keys (S : Finset Key) (f : Key → ℂ)
    (off : ∀ i, i ∉ S → f i = 0) :
    (∑ i : ↥S, f i.val) = ∑ i : Key, f i := by
  calc
    _ = ∑ i ∈ S, f i := by
      refine Finset.sum_bij (fun (i : ↥S) _ => i.val) ?_ ?_ ?_ ?_
      · exact fun i _ => i.property
      · exact fun _ _ _ _ e => Subtype.ext e
      · exact fun i hi => ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩
      · exact fun _ _ => rfl
    _ = _ := Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => off i hi)

theorem key_zero (hq : IsPrimitiveRoot q 22)
    (S Z : Finset Key) (f : Key → ℂ) (off : ∀ i, i ∉ S → f i = 0)
    (zero : ∀ j ∈ Z, shortWave q f j = 0) (n : S.card ≤ Z.card) : f = 0 := by
  have sz : Fintype.card ↥S ≤ Fintype.card ↥Z := by
    rwa [Fintype.card_coe,Fintype.card_coe]
  let incl (i : Fin (Fintype.card ↥S)) : Fin (Fintype.card ↥Z) :=
    ⟨i.val,lt_of_lt_of_le i.isLt sz⟩
  let b (i : Fin (Fintype.card ↥S)) : Key :=
    ((Fintype.equivFin ↥Z).symm (incl i)).val
  have inj : Function.Injective b := by
    intro i j e
    have eqn : incl i = incl j := (Fintype.equivFin ↥Z).symm.injective (Subtype.ext e)
    have e := congrArg Fin.val eqn
    exact Fin.ext e
  have hw := Cyc22.Eleven.Fixture.Transport.Decone.Ledger.Lobe.primitive_wave hq
  have kill : (fun i : ↥S => f i.val) = 0 := by
    refine Cyc22.Prime11.square_zero hw (fun i : ↥S => i.val)
      (fun _ _ h => Subtype.ext h) b inj (fun i : ↥S => f i.val) ?_
    intro j
    have inZ : b j ∈ Z := ((Fintype.equivFin ↥Z).symm (incl j)).property
    have e := on_keys S (fun i => ((q^12)^(b j).val)^i.val * f i)
      (fun i hi => by rw [off i hi,mul_zero])
    exact e.trans (zero _ inZ)
  funext i
  by_cases m : i ∈ S
  · exact congrFun kill ⟨i,m⟩
  · exact off i m

theorem present (one : ExactSupport x V) (two : ExactSupport (wave q x) Aᶜ) :
    x ∈ K q A V := by
  constructor
  · intro i hi
    by_contra nz
    exact hi ((one i).mp nz)
  · intro j hj
    rw [wave_read]
    by_contra nz
    exact Finset.mem_compl.mp ((two j).mp nz) hj

theorem on_bit (hx : x ∈ K q A V) (b : Bool) (i : Key)
    (hi : i ∉ layer V b) : component x b i = 0 :=
  hx.1 (tag b i) (fun h => hi ((in_layer V b i).mpr h))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
end
