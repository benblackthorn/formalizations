module

public import Cyc22EraseSplitVacant

public section

/- Delete exactly |vacant| coordinates of one input bit. The
   other bit then follows from prime uncertainty at the same q. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
open scoped BigOperators Classical

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

theorem outside_shared (hq : IsPrimitiveRoot q 22) (hx : x ∈ K q A V)
    (b : Bool) (vanish : component x b = 0)
    (j : Key) (hj : j ∈ (shared A)ᶜ) :
    shortWave q (component x (!b)) j = 0 := by
  have test : tag false j ∈ A ∨ tag true j ∈ A := by
    by_contra none
    apply Finset.mem_compl.mp hj
    exact Finset.mem_inter.mpr
      ⟨(in_layer _ _ _).mpr (Finset.mem_compl.mpr (fun e => none (Or.inl e))),
       (in_layer _ _ _).mpr (Finset.mem_compl.mpr (fun e => none (Or.inr e)))⟩
  rcases test with hf | ht
  · have g := hx.2 _ hf
    rw [physical_split hq] at g
    cases b <;> simpa [vanish,shortWave] using g
  · have g := hx.2 _ ht
    rw [physical_split hq] at g
    cases b <;> simpa [vanish,shortWave] using g

theorem recover (hq : IsPrimitiveRoot q 22) (hx : x ∈ K q A V)
    (b : Bool) (weak : (layer V (!b)).card ≤ ((shared A)ᶜ).card)
    (vanish : component x b = 0) : x = 0 := by
  have other := key_zero hq (layer V (!b)) (shared A)ᶜ (component x (!b))
    (on_bit hx (!b)) (outside_shared hq hx b vanish) weak
  funext i
  change x i = 0
  obtain ⟨⟨d,t⟩,rfl⟩ := address.surjective i
  change x (tag d t) = 0
  cases b <;> cases d
  · exact congrFun vanish t
  · exact congrFun other t
  · exact congrFun other t
  · exact congrFun vanish t

/-- Linear restriction of the nullspace to selected keys in one parity layer. -/
@[expose] def selectBit (q : ℂ) (A V : Finset G) (b : Bool) (T : Finset Key) :
    K q A V →ₗ[ℂ] (↥T → ℂ) where
  toFun z i := component z.val b i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem select_bound (hq : IsPrimitiveRoot q 22) (b : Bool)
    (weak : (layer V (!b)).card ≤ ((shared A)ᶜ).card)
    (few : (vacant A).card ≤ (layer V b).card) :
    dim q A V ≤ (layer V b).card - (vacant A).card := by
  obtain ⟨S,sub,sz⟩ := Finset.exists_subset_card_eq few
  let T := layer V b \ S
  let g := selectBit q A V b T
  have bot : LinearMap.ker g = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro z hz
    change g z = 0 at hz
    change z = 0
    apply Subtype.ext
    apply recover hq z.property b weak
    refine key_zero hq S (vacant A) (component z.val b) ?_ (empty_key hq z.property b) sz.le
    intro i hi
    by_cases mem : i ∈ layer V b
    · exact congrFun hz ⟨i,Finset.mem_sdiff.mpr ⟨mem,hi⟩⟩
    · exact on_bit z.property b i mem
  have step := g.finrank_range_add_finrank_ker
  have hbot : Module.finrank ℂ (LinearMap.ker g) = 0 := by rw [bot]; simp
  rw [hbot,add_zero] at step
  have cap := (LinearMap.range g).finrank_le
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at cap
  have price : T.card = (layer V b).card - (vacant A).card := by
    rw [show T = layer V b \ S from rfl,Finset.card_sdiff_of_subset sub,sz]
  rw [← price,dim,← step]
  exact cap

theorem bit_bound (hq : IsPrimitiveRoot q 22) (ca : A.card = 11) (cv : V.card = 11)
    (one : ExactSupport x V) (two : ExactSupport (wave q x) Aᶜ) (b : Bool) :
    (shared A).card < (layer V b).card ∧
    dim q A V ≤ (layer V b).card - (shared A).card := by
  have nz := (mixed_eleven hq ca cv one two).1 b
  have lt := vacancies_lt (A := A) hq one two b nz
  have count := partition A
  have gc : Fintype.card G = 22 := ZMod.card 22
  rw [Finset.card_compl,gc,ca] at count
  have eqn : (vacant A).card = (shared A).card := by
    change (vacant A).card + 11 = 11 + (shared A).card at count
    linarith only [count]
  rw [← eqn]
  refine ⟨lt,select_bound hq b ?_ lt.le⟩
  have size := other_bit V b
  rw [Finset.card_compl,Fintype.card_fin]
  exact Nat.le_sub_of_add_le (by linarith only [size,cv,lt,eqn])

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
end
