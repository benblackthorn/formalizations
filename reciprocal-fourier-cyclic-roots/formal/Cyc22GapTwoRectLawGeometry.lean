module

public import Cyc22Shared93Supported
public import Cyc22Shared93Spanning

public section
open RF.T41.Fourteen.Newton.JZero renaming spin → sign

open scoped BigOperators

namespace Cyc22.GapTwo

open Shared93 Shared93.Dual Shared93.Orbit

variable {q : ℂ} {L H : Shore} {X Y M N : Finset Key} {l : Bool}

/-- Short Fourier row, always indexed by the actual minority keys. -/
@[expose] noncomputable def trill := @Cyc22.Shared93.Dual.packet

/-- Signed cancellation of packet and trill on both prescribed layers. -/
@[expose] def ThreeLaw (q : ℂ) (X Y M N : Finset Key) (u v : Key → ℂ) : Prop :=
  ∀ b : Bool, ∀ t ∈ layer M N b,
    packet q X u t + sign b * trill q Y v t=0

theorem trill_eq_packet (q : ℂ) (Y : Finset Key) (v : Key → ℂ) (t : Key) :
    trill q Y v t = packet q Y v t := rfl

theorem ThreeLaw.first {u v : Key → ℂ} (law : ThreeLaw q X Y M N u v)
    {t : Key} (h : t ∈ M) : packet q X u t = -packet q Y v t := by
  have e := law false t h
  rw [show sign false=1 by rfl,one_mul,trill_eq_packet] at e
  exact eq_neg_of_add_eq_zero_left e

theorem ThreeLaw.second {u v : Key → ℂ} (law : ThreeLaw q X Y M N u v)
    {t : Key} (h : t ∈ N) : packet q X u t = packet q Y v t := by
  have e := law true t h
  rw [show sign true= -1 by rfl,neg_one_mul,trill_eq_packet,← sub_eq_add_neg] at e
  exact sub_eq_zero.mp e

namespace Back

variable {f : Bool}

theorem entry_both (hq : IsPrimitiveRoot q 22) (l f b : Bool) (t : Key)
    (u v : Key → ℂ) (X Y : Finset Key) :
    (∑ x ∈ X, u x * entry q (label l x) (label (bitAt f b) t)) +
      (∑ y ∈ Y, v y * entry q (label (!l) y) (label (bitAt f b) t)) =
    phase l (bitAt f b) *
      (packet q X u t + sign b * trill q Y (fun y => sign f * v y) t) := by
  have long :
      (∑ x ∈ X, u x * entry q (label l x) (label (bitAt f b) t)) =
      phase l (bitAt f b) * packet q X u t := by
    rw [packet,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [entry_label hq]
    ring
  have shift : phase (!l) (bitAt f b) = phase l (bitAt f b)*sign f*sign b := by
    cases l <;> cases f <;> cases b <;> simp [phase,sign,bitAt]
  have short :
      (∑ y ∈ Y, v y * entry q (label (!l) y) (label (bitAt f b) t)) =
      phase l (bitAt f b)*(sign b*trill q Y (fun y => sign f*v y) t) := by
    rw [trill,packet,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [entry_label hq,shift]
    ring
  rw [long,short,mul_add]

theorem back_load (hq : IsPrimitiveRoot q 22)
    (lo : presents L l X Y) (hi : presents H f M N)
    (bad : (block q L H).rank<L.card) :
    ∃ u v : Key → ℂ, ((∃ x ∈ X, u x ≠ 0) ∨ (∃ y ∈ Y, v y ≠ 0)) ∧
      ThreeLaw q X Y M N u v := by
  obtain ⟨u,v,live,read⟩ := (relation_iff q X Y M N l f).mp
    (relation_of_rank lo hi bad)
  refine ⟨u,fun y => sign f*v y,?_,?_⟩
  · rcases live with h|⟨y,hy,ne⟩
    · exact Or.inl h
    · exact Or.inr ⟨y,hy,mul_ne_zero (by cases f <;> simp [sign]) ne⟩
  · intro b t ht
    have e := (entry_both hq l f b t u v X Y).symm.trans (read b t ht)
    exact (mul_eq_zero.mp e).resolve_left
      (by cases l <;> cases f <;> cases b <;> simp [phase,sign,bitAt])

end Back

theorem trio_window (hq : IsPrimitiveRoot q 22) (sx : X.card=7)
    (cap : 7 ≤ (M ∪ N).card) {u v : Key → ℂ} (law : ThreeLaw q X Y M N u v)
    (dead : ∀ y ∈ Y, v y=0) : ∀ x ∈ X, u x=0 := by
  let k (j : ↥(M ∪ N)) := j.val
  have win : window X 6 k :=
    ⟨by omega,by omega,M ∪ N,by omega,fun t ht => ⟨⟨t,ht⟩,rfl⟩⟩
  have clear (t : Key) : trill q Y v t=0 :=
    Finset.sum_eq_zero fun y h => by rw [dead y h,zero_mul]
  have gone (j : ↥(M ∪ N)) : packet q X u (k j)=0 := by
    rcases Finset.mem_union.mp j.property with m|n
    · simpa only [k,clear,mul_zero,add_zero] using law false j.val m
    · simpa only [k,clear,mul_zero,add_zero] using law true j.val n
  exact packet_injective hq win sx u gone

end Cyc22.GapTwo
