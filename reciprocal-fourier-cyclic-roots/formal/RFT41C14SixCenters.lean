module

public import RFT41C14SixCross

public section

/- The actual omitted-marker cofactors after eliminating the repeated slot. The two center
equalities are a necessary guard; the remaining signed scalar is retained. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity

variable {q ψ : ℂ} {P M X Y : Finset I} {h a b i j k : I}

/-- A translated hole exponent. No gauge is chosen at a second root. -/
def slot (a h k j i : I) := a*(k-j) - h*i

theorem spike_pair (hp : IsPrimitiveRoot ψ 7)
    (fr : Five.Frame P M a b i j k) (h : I) :
    marked ψ P h (Five.gen ψ a b k i j k) i -
    marked ψ P h (Five.gen ψ a b k i j k) j =
      7 * (wave ψ (slot a h k j i) - wave ψ (slot b h k j i) -
        (wave ψ (slot b h k i j) - wave ψ (slot a h k i j))) := by
  unfold marked
  rw [Five.spectrum hp fr k i,Five.spectrum hp fr k j]
  simp only [ite_true,ite_eq_right fr.ij,ite_eq_right fr.ij.symm,
    ite_eq_right fr.ik,ite_eq_right fr.jk,
    add_zero,zero_add,sub_self,Five.wedge,mul_zero]
  have phase (s t : I) : wave ψ (s-t) = wave ψ s * wave ψ (-t) := by
    rw [sub_eq_add_neg,join hp]
  simp only [slot,phase]
  ring

theorem slot_ne (ab : a ≠ b) (jk : j ≠ k) (h i : I) :
    slot a h k j i ≠ slot b h k j i := by
  intro e
  unfold slot at e
  apply mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr jk.symm)
  linear_combination e

theorem slot_other (ah : a ≠ h) (ij : i ≠ j) (k : I) :
    slot a h k j i ≠ slot a h k i j := by
  intro e
  unfold slot at e
  apply mul_ne_zero (sub_ne_zero.mpr ah) (sub_ne_zero.mpr ij)
  linear_combination e

theorem center_need (hp : IsPrimitiveRoot ψ 7) (fr : Five.Frame P M a b i j k)
    (ph : h ∈ P) (even : GloballyEven ψ
      (marked ψ P h (Five.gen ψ a b k i j k) i -
       marked ψ P h (Five.gen ψ a b k i j k) j)) :
    a+b=2*h ∧ i+j=2*k := by
  have out : h ∉ ({a,b} : Finset I) := by rw [← fr.holes]; simp [ph]
  have ah : a ≠ h := fun e => out (by rw [← e]; simp)
  have bh : b ≠ h := fun e => out (by rw [← e]; simp)
  rw [spike_pair hp fr] at even
  obtain ⟨e,f⟩ := forced_cross hp
    (slot_ne fr.ab fr.jk h i) (slot_other ah fr.ij k)
    (slot_other bh fr.ij.symm k) even
  unfold slot at e f
  constructor
  · apply mul_left_cancel₀ (sub_ne_zero.mpr fr.ij)
    linear_combination e + f
  · apply mul_left_cancel₀ (sub_ne_zero.mpr fr.ab)
    linear_combination f - e

theorem center_cancel (hp : IsPrimitiveRoot ψ 7) (fr : Five.Frame P M a b i j k)
    (s : a+b=2*h) (t : i+j=2*k) :
    marked ψ P h (Five.gen ψ a b k i j k) i -
    marked ψ P h (Five.gen ψ a b k i j k) j = 0 := by
  have two : (2 : I) ≠ 0 := by decide
  have e : slot a h k j i = slot b h k i j := by
    unfold slot
    apply mul_left_cancel₀ two
    linear_combination (i-j)*s - (a-b)*t
  have f : slot b h k j i = slot a h k i j := by
    unfold slot
    apply mul_left_cancel₀ two
    linear_combination (i-j)*s + (a-b)*t
  rw [spike_pair hp fr,e,f,sub_self,mul_zero]

theorem two_missing (hq : IsPrimitiveRoot q 14)
    (both : X ∩ Y={h}) (dim : (X ∪ Y).card=M.card+1)
    (fr : Five.Frame (X ∪ Y) M a b i j k) :
    Signed (-q) X Y M {i,j} ↔ a+b=2*h ∧ i+j=2*k ∧
      marked (-q) Y h (Five.gen (-q) a b k i j k) i =
      marked (-q) Y h (Five.gen (-q) a b k i j k) j := by
  have hp := seven_root hq
  have ni : i ∈ ({i,j} : Finset I) := by simp
  have nj : j ∈ ({i,j} : Finset I) := by simp
  rw [lever_frame hq both (N := {i,j}) ⟨i,ni⟩ dim fr k]
  constructor
  · intro step
    have eq := steady_pair hp step ni nj
    have ord := mark_order hp Y h (Five.gen_integral hp a b k i j k)
    have ph : h ∈ X ∪ Y := Finset.mem_union.mpr (.inl (at_joint both).1)
    obtain ⟨s,t⟩ := center_need hp fr ph ⟨_,order_sub hp (ord i) (ord j),eq⟩
    rw [center_cancel hp fr s t] at eq
    exact ⟨s,t,sub_eq_zero.mp
      ((mul_eq_zero.mp eq.symm).resolve_left (by norm_num))⟩
  · rintro ⟨s,t,scalar⟩
    apply steady_back hp
    rw [center_cancel hp fr s t,scalar,sub_self,mul_zero]

end RF.T41.Fourteen.Rows.Six
