module

public import Cyc22EraseSplitTwo

public section

/- One empty long label inverts the single remaining short input,
   without a choice of normalization or a restricted support census. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Disjoint
open scoped BigOperators Classical
open Polynomial

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

theorem hole_kill (hq : IsPrimitiveRoot q 22) (hx : x ∈ K q A V)
    (empty : (paired Aᶜ).card = 0) (cw : (Aᶜ).card = 11)
    (mix : ∀ d : Bool, 0 < (layer Aᶜ d).card)
    (b : Bool) (i l : Key) (hole : l ∉ layer V (!b))
    (one : ∀ t, t ≠ i → component x b t = 0) : x (tag b i) = 0 := by
  have z : fwd q (fwd q x) (-(tag (!b) l)) = 0 := by
    apply (twice hq x _).mpr
    rw [neg_neg]
    exact on_bit hx (!b) l hole
  change (∑ k, phase q (-(tag (!b) l)) k * fwd q x k) = 0 at z
  rw [two_sums,half_sum hq hx empty b i l one false,
    half_sum hq hx empty b i l one true] at z
  have eqn : aeval (q^12) (signed Aᶜ i l) * (2 * x (tag b i)) = 0 := by
    rw [signed,map_sub,map_sum,map_sum,sub_mul]
    simpa [sub_eq_add_neg] using z
  have nz := signed_nonzero hq Aᶜ i l cw mix
  have u := (mul_eq_zero.mp eqn).resolve_left nz
  exact (mul_eq_zero.mp u).resolve_left (by norm_num)

theorem delete_one (hq : IsPrimitiveRoot q 22) (A V : Finset G)
    (empty : (paired Aᶜ).card = 0) (cw : (Aᶜ).card = 11) (cv : V.card = 11)
    (mix : ∀ d : Bool, 0 < (layer Aᶜ d).card)
    (b : Bool) (i : Key) (mem : i ∈ layer V b) :
    dim q A V + 1 ≤ (layer V b).card := by
  have pair := other_bit V b
  have pos := Finset.card_pos.mpr (show (layer V b).Nonempty from ⟨i,mem⟩)
  have room : 0 < ((layer V (!b))ᶜ).card := by
    rw [Finset.card_compl,Fintype.card_fin]
    exact Nat.sub_pos_of_lt (by linarith only [pair,cv,pos])
  obtain ⟨l,out⟩ := Finset.card_pos.mp room
  have weak : (layer V (!b)).card ≤ ((shared A)ᶜ).card := by
    change (shared A).card = 0 at empty
    rw [Finset.card_compl,Fintype.card_fin,empty]
    change (layer V (!b)).card ≤ 11
    linarith only [pair,cv,pos]
  let g := selectBit q A V b ((layer V b).erase i)
  have bot : LinearMap.ker g = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro z hz
    change g z = 0 at hz
    change z = 0
    apply Subtype.ext
    have one : ∀ t, t ≠ i → component z.val b t = 0 := by
      intro t ne
      by_cases hit : t ∈ layer V b
      · exact congrFun hz ⟨t,Finset.mem_erase.mpr ⟨ne,hit⟩⟩
      · exact on_bit z.property b t hit
    apply recover hq z.property b weak
    funext t
    by_cases e : t = i
    · subst t
      exact hole_kill hq z.property empty cw mix b i l (Finset.mem_compl.mp out) one
    · exact one t e
  have step := g.finrank_range_add_finrank_ker
  have hz : Module.finrank ℂ (LinearMap.ker g) = 0 := by rw [bot]; simp
  rw [hz,add_zero] at step
  have cap := (LinearMap.range g).finrank_le
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,step] at cap
  have p := Finset.card_erase_add_one mem
  change Module.finrank ℂ (K q A V) + 1 ≤ (layer V b).card
  linarith only [p,cap]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Disjoint
end
