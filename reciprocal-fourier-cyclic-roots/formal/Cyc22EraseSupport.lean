module

public import Cyc22EraseForce

public section

/- Recover the marked annihilator from its actual moving rows.
   The two masks are A and B=freqZeros V in this order. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving
open scoped BigOperators Classical

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

/-- Annihilating coefficient pair supported on the prescribed time and frequency sets. -/
structure Supported (q : ℂ) (k : ↥(roster q)) (d b : G → ℂ) : Prop where
  annihilate : ∀ i, d i + dual q b i = 0
  time : ∀ i ∈ (A q k)ᶜ, d i = 0
  freq : ∀ j ∈ (B q k)ᶜ, b j = 0

theorem Germ.supported (m : Germ R q k h w) : Supported q k h (u0 q h) := by
  have md (i : G) : m.p (m.timeDual i) = h i := m.markedD i
  have mu (j : G) : m.p (m.freqDual j) = u0 q h j := m.markedU j
  have mr : m.p m.rad = 0 := m.markedR
  constructor
  · intro i
    have e := congrArg m.p (m.dual_eq i)
    rw [map_add,md,map_zero] at e
    have read : m.p (dual q m.freqDual i) = dual q (u0 q h) i := by
      simp only [dual,map_sum,map_mul,m.p.commutes,mu]
    rw [read] at e
    exact e
  · intro i hi
    have e := congrArg m.p (m.time_eq i)
    rw [map_mul,m.valueX,md,mr] at e
    exact (mul_eq_zero.mp e).resolve_left
      (fun z => Finset.mem_compl.mp hi ((m.timeSet i).mp z))
  · intro j hj
    have e := congrArg m.p (m.freq_eq j)
    rw [map_mul,m.valueY,mu,map_neg,mr,neg_zero] at e
    exact (mul_eq_zero.mp e).resolve_left
      (fun z => Finset.mem_compl.mp hj ((m.freqSet j).mp z))

variable {d b : G → ℂ}

theorem Supported.pair (H : Supported q k d b) (v : G → ℂ) :
    (∑ i ∈ A q k, d i*v i) + (∑ j ∈ B q k, b j*fwd q v j) = 0 := by
  have zero : fwd q (fun _ => (0:ℂ)) = fun _ => 0 := by
    funext j
    simp [fwd]
  have e := pair_sum q v (fun _ => (0:ℂ)) d b H.annihilate
  simp only [zero,sub_zero] at e
  have L : (∑ i ∈ (A q k)ᶜ, d i*v i) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [H.time i hi,zero_mul]
  have lightB : (∑ j ∈ (B q k)ᶜ, b j*fwd q v j) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [H.freq j hj,zero_mul]
  rw [split_sum (A q k) (fun i => d i*v i),
      split_sum (B q k) (fun j => b j*fwd q v j),L,lightB,add_zero,add_zero] at e
  exact e

theorem Supported.recover (H : Supported q k d b) (I : G) (nz : d I ≠ 0)
    (v : G → ℂ) (time : ∀ i ∈ A q k, i ≠ I → v i = 0)
    (freq : ∀ j ∈ B q k, fwd q v j = 0) : v I = 0 := by
  have hi : I ∈ A q k := by
    by_contra no
    exact nz (H.time I (Finset.mem_compl.mpr no))
  have single_term : (∑ i ∈ A q k, d i*v i) = d I*v I := by
    calc
      _ = ∑ i ∈ A q k, if i = I then d I*v I else 0 := by
        apply Finset.sum_congr rfl
        intro i mem
        by_cases e : i = I
        · rw [e,ite_eq_left rfl]
        · rw [ite_eq_right e,time i mem e,mul_zero]
      _ = _ := by simp [hi]
  have z : (∑ j ∈ B q k, b j*fwd q v j) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [freq j hj,mul_zero]
  have e := H.pair v
  rw [single_term,z,add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left nz

end Cyc22.LengthInterface.Erasure.Moving
end
