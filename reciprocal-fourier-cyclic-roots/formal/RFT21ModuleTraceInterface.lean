module

public import RFT21ModuleChangeInterface

public section

/- Only diagonals of the two rectangular products are required.
   Their traces agree even when one basis is empty. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Comparison
open scoped BigOperators Classical
open Polynomial

variable {A B : Type} [CommRing A] [CommRing B]
variable [Algebra ℂ A] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
variable {I J : Type} [Fintype I] [Fintype J]

variable {s d : A} {c c' : ℂ} {v : I → B} {w : J → B}

theorem Frame.diagonal (h : Frame s c v)
    (inj : Function.Injective (fun z : B => algebraMap A B (gap s c) * z))
    {p q : Polynomial ℂ} {M : I → J → Polynomial ℂ} {N : J → I → Polynomial ℂ}
    (hm : ∀ i, action s B p * v i = ∑ j, action s B (M i j) * w j)
    (hn : ∀ j, action s B q * w j = ∑ i, action s B (N j i) * v i)
    (i : I) : (∑ j, M i j * N j i) = p*q := by
  let a : I → Polynomial ℂ := fun k => ∑ j, M i j * N j k
  let b : I → Polynomial ℂ := fun k => if k = i then p*q else 0
  have prod : (∑ k, action s B (a k) * v k) = action s B (p*q) * v i := by
    calc
      _ = ∑ j, action s B (M i j) * (∑ k, action s B (N j k) * v k) := by
        simp only [a,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
        rw [Finset.sum_comm]
      _ = action s B q * (∑ j, action s B (M i j) * w j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [← hn,mul_left_comm]
      _ = _ := by rw [← hm,map_mul]; ring
  have diag : (∑ k, action s B (b k) * v k) = action s B (p*q) * v i := by
    rw [Finset.sum_eq_single_of_mem (f:=fun k => action s B (b k) * v k)
      i (Finset.mem_univ _) (fun k _ ne => by
      simp only [b,ite_eq_right ne,map_zero,zero_mul])]
    simp only [b,ite_eq_left rfl]
  have zero : (∑ k, action s B (a k - b k) * v k) = 0 := by
    simp only [map_sub,sub_mul,Finset.sum_sub_distrib,prod,diag,sub_self]
  have eq := h.free inj (fun k => a k - b k) zero i
  change a i - b i = 0 at eq
  simp only [b,ite_eq_left rfl,sub_eq_zero] at eq
  exact eq

theorem equal_card (h : Frame s c v) (h' : Frame s c' w)
    (fg : Module.Finite A B) (hc : Clears s d)
    (u u' : A →ₐ[ℂ] ℂ) (hs : u s = c) (ht : u' s = c')
    (hd : u d ≠ 0) (hd' : u' d ≠ 0)
    (inj : Function.Injective (fun z : B => algebraMap A B (gap s c) * z))
    (inj' : Function.Injective (fun z : B => algebraMap A B (gap s c') * z)) :
    Fintype.card I = Fintype.card J := by
  obtain ⟨p,hp,M,hm⟩ := h'.transition fg hc u' ht hd' v
  obtain ⟨q,hq,N,hn⟩ := h.transition fg hc u hs hd w
  have dx := h.diagonal inj hm hn
  have dy := h'.diagonal inj' hn hm
  have tr : (∑ _i : I, p*q) = ∑ _j : J, p*q := by
    calc
      _ = ∑ i, ∑ j, M i j * N j i := Finset.sum_congr rfl (fun i _ => (dx i).symm)
      _ = ∑ j, ∑ i, N j i * M i j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = _ := Finset.sum_congr rfl fun j _ => (dy j).trans (mul_comm _ _)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at tr
  have hcard : (Fintype.card I : Polynomial ℂ) = Fintype.card J :=
    mul_right_cancel₀ (mul_ne_zero hp hq) tr
  exact Nat.cast_injective hcard

end Comparison
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
