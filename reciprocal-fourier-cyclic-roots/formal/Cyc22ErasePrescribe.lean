module

public import Cyc22EraseSwitch

public section

/- Finite square surjectivity gives arbitrary values on every
   original marked row except I. There is no transpose sign twist. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving
open scoped BigOperators Classical

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

theorem prescribe (m : Germ R q k h w) (line : PrimalLine q k w)
    (ca : (A q k).card = 11) (cb : (B q k).card = 11)
    (I L : G) (hi : h I ≠ 0) (hl : wave q w L ≠ 0)
    (f g : G → ℂ) : ∃ v : G → ℂ,
      (∀ i ∈ A q k, i ≠ I → v i = f i) ∧
      (∀ j ∈ B q k, fwd q v j = g j) := by
  let e : G ≃ Slot q k := Fintype.equivOfCardEq (slot_count ca cb)
  let y : Slot q k → ℂ := Sum.elim (fun i => f i.val) (fun j => g j.val)
  have onto : Function.Surjective (switched e I L) :=
    LinearMap.injective_iff_surjective.mp (switch_injective m line e I L hi hl)
  obtain ⟨v,hv⟩ := onto (y ∘ e)
  have atRow (s : Slot q k) : row q k I L v s = y s := by
    rw [← switched_at e,hv,Function.comp_apply,e.apply_symm_apply]
  refine ⟨v,?_,?_⟩
  · intro i iA n
    have r := atRow (.inl ⟨i,iA⟩)
    change (if i = I then v L else v i) = f i at r
    simpa only [ite_eq_right n] using r
  · intro j jB
    exact atRow (.inr ⟨j,jB⟩)

variable {d b : G → ℂ}

theorem Supported.difference (main : Supported q k h (u0 q h)) (other : Supported q k d b)
    (c : ℂ) (v : G → ℂ) :
    (∑ i ∈ A q k, (d i-c*h i)*v i) +
      (∑ j ∈ B q k, (b j-c*u0 q h j)*fwd q v j) = 0 := by
  simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [sub_add_sub_comm,← mul_add,main.pair v,other.pair v,mul_zero,sub_self]

theorem test_remaining (m : Germ R q k h w) (line : PrimalLine q k w)
    (ca : (A q k).card = 11) (cb : (B q k).card = 11)
    (I L : G) (hi : h I ≠ 0) (hl : wave q w L ≠ 0)
    (other : Supported q k d b) (c : ℂ) (fixed : d I - c*h I = 0)
    (f g : G → ℂ) :
    (∑ i ∈ A q k, (d i-c*h i)*f i) +
      (∑ j ∈ B q k, (b j-c*u0 q h j)*g j) = 0 := by
  obtain ⟨v,va,vb⟩ := prescribe m line ca cb I L hi hl f g
  have time : (∑ i ∈ A q k, (d i-c*h i)*f i) =
      ∑ i ∈ A q k, (d i-c*h i)*v i := by
    apply Finset.sum_congr rfl
    intro i iA
    by_cases n : i = I
    · rw [n,fixed,zero_mul,zero_mul]
    · rw [va i iA n]
  have freq : (∑ j ∈ B q k, (b j-c*u0 q h j)*g j) =
      ∑ j ∈ B q k, (b j-c*u0 q h j)*fwd q v j := by
    apply Finset.sum_congr rfl
    intro j jB
    rw [vb j jB]
  rw [time,freq]
  exact m.supported.difference other c v

end Cyc22.LengthInterface.Erasure.Moving
end
