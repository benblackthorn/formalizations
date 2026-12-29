module

public import Cyc22EraseLiveContact

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical

variable {Q R : Finset Key} {W D : Key → Key}

theorem sixth_transfer (cq : Q.card = 5) (cr : R.card = 6)
    (law : squares Q - squares R + (keySum Q - keySum R)^2 = 0)
    (p : Carried Q W) (m : Carried R D) (base : ∀ j, j < 4 → mu W j = 0)
    (agree : ∀ j, j < 6 → mu D j = mu W j) : mu W 6 = mu D 6 := by
  by_cases someW : ∃ x, W x ≠ 0
  · have based : Contact Q Q W W := by
      obtain ⟨x,hx⟩ := someW
      exact ⟨p,p,base,fun _ _ => rfl,⟨x,Or.inl hx⟩⟩
    have west := based.sixth cq
    have east := quadratic 4 R D cr m (by
      intro j hj
      rw [agree j (hj.trans (by decide : (4:ℕ) < 6)),base j hj])
    change 2 * mu D 6 = 2 * keySum R * mu D 5 + (squares R - keySum R^2)*mu D 4 at east
    rw [agree 5 (by decide),agree 4 (by decide),based.fifth cq] at east
    rw [based.fifth cq] at west
    apply sub_eq_zero.mp
    apply cancel 2 _ (by decide)
    rw [mul_sub, west, east]
    calc
      _ = mu W 4 * (squares Q - squares R + (keySum Q - keySum R)^2) := by ring
      _ = 0 := by rw [law,mul_zero]
  · have gone (x : Key) : W x = 0 := by
      by_contra ne
      exact someW ⟨x,ne⟩
    have dead := zero_moments 6 R D cr m (by
      intro j hj
      rw [agree j hj]
      simp [mu,gone])
    simp [mu,dead,gone]

theorem matching {s t : Key → Key}
    (cq : Q.card = 5) (cr : R.card = 6)
    (law : squares Q - squares R + (keySum Q - keySum R)^2 = 0)
    (p : Carried Q (fun x => s x+t x)) (m : Carried R (fun x => s x-t x))
    (lo : Low 7 s) (lt : Low 5 t) : mu t 6 = 0 := by
  have sum (j : ℕ) : mu (fun x => s x+t x) j = mu s j + mu t j := by
    simp only [mu,add_mul,Finset.sum_add_distrib]
  have sub (j : ℕ) : mu (fun x => s x-t x) j = mu s j - mu t j := by
    simp only [mu,sub_mul,Finset.sum_sub_distrib]
  have six := sixth_transfer cq cr law p m (by
    intro j hj
    rw [sum,lo j (Nat.add_lt_add_right hj 7),
      lt j (Nat.add_lt_add_right (hj.trans (by decide : (4:ℕ) < 6)) 5),add_zero]) (by
    intro j hj
    rw [sum,sub,lt j (Nat.add_lt_add_right hj 5),add_zero,sub_zero])
  rw [sum,sub] at six
  apply cancel 2 _ (by decide)
  calc
    _ = (mu s 6 + mu t 6) - (mu s 6 - mu t 6) := by ring
    _ = 0 := sub_eq_zero.mpr six

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
