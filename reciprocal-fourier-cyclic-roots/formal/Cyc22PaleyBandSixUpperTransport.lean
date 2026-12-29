module

public import Cyc22PaleyBandSixUpperRebase

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

variable {q : C22ProjectiveRoot} {M L P N : Keys} {A B : Signal}

theorem contained_after (q : C22ProjectiveRoot) (s k : F) {d : F} (hd : d ≠ 0)
    (ha : Within M A) : Within (peel s d M) (rebase q s d k A) := by
  intro x hx
  have he : A (s+x*d) ≠ 0 := by
    intro hy
    exact hx (by rw [rebase,SevenField.FiveSide.pull,hy,zero_mul])
  exact Finset.mem_image.mpr ⟨_,ha _ he,by
    rw [add_sub_cancel_left,mul_assoc,mul_inv_cancel₀ hd,mul_one]⟩

theorem undo_word (s k : F) {d : F} (hd : d ≠ 0) (h : rebase q s d k A = 0) :
    A = 0 := by
  funext x
  have e : s + (x-s)*d⁻¹*d = x := by
    rw [mul_assoc,inv_mul_cancel₀ hd,mul_one]
    ring
  have hh := congrFun h ((x-s)*d⁻¹)
  rw [rebase,SevenField.FiveSide.pull,e,Pi.zero_apply] at hh
  exact (mul_eq_zero.mp hh).resolve_right (capWave_ne q _)

theorem move (s k : F) {d : F} (hd : d ≠ 0) (g : ChannelsAt q M L P N A B) :
    ChannelsAt q (peel s d M) (peel s d L) (tone k d P) (tone k d N)
      (rebase q s d k A) (rebase q s d k B) := by
  refine ⟨contained_after q s k hd g.left,contained_after q s k hd g.right,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have h := g.plus y hy
    rw [ft_add,Pi.add_apply] at h ⊢
    apply mul_right_cancel₀ (capWave_ne q ((y-k)*s))
    rw [add_mul,phase q s k hd A,phase q s k hd B,zero_mul,h]
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have h := g.minus y hy
    rw [ft_sub,Pi.sub_apply] at h ⊢
    apply mul_right_cancel₀ (capWave_ne q ((y-k)*s))
    rw [sub_mul,phase q s k hd A,phase q s k hd B,zero_mul,h]
  · exact fun h => g.nontrivial ⟨undo_word s k hd h.1,undo_word s k hd h.2⟩

theorem peel_unique (s : F) {d : F} (hd : d ≠ 0) (D : Keys) :
    peel s d (arcs s d D) = D := by
  have e : (fun x : F => (x-s)*d⁻¹) ∘ (fun x : F => s+x*d) = id := by
    funext x
    simp only [Function.comp_apply,id_eq,add_sub_cancel_left,mul_assoc,
      mul_inv_cancel₀ hd,mul_one]
  rw [peel,arcs,Finset.image_image,e,Finset.image_id]

theorem peel_short (s : F) {d : F} (hd : d ≠ 0) :
    peel s d (shorter s d) = {1,-1} := by
  have h : shorter s d = arcs s d {1,-1} := by
    simp [shorter,arcs,sub_eq_add_neg]
  rw [h,peel_unique s hd]

theorem tone_short (k : F) {d : F} (hd : d ≠ 0) :
    tone k d⁻¹ (shorter k d) = {1,-1} := by
  change peel k d (shorter k d) = _
  exact peel_short k hd

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
