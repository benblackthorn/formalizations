module

public import Cyc22EraseLiveThreeDisjoint

public section

/- Center the two column triples together. The signed row product acquires
   a single phase shift independent of the row key. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
open scoped BigOperators Classical
open First (Packet flat shift dot)

/-- Subtraction of a common center from all three coordinates. -/
@[expose] def center (t : Triad) (a : Axis) : Triad := (t.1-a,t.2.1-a,t.2.2-a)
/-- Mean of three residues using four as the inverse of three. -/
@[expose] def mean (t : Triad) := 4 * mass t

theorem centered (t : Triad) : mass (center t (mean t)) = 0 := by
  have e : ∀ x : Axis, 3*(4*x)=x := by decide
  calc
    _ = mass t - 3*(4*mass t) := by simp only [mass,center,mean]; ring
    _ = _ := by rw [e,sub_self]

theorem keep_separate {t : Triad} (st : Separate t) (a : Axis) :
    Separate (center t a) := by
  have f (u v : Axis) (h : u ≠ v) : u-a ≠ v-a := by
    intro e
    have h' := congrArg (fun x => x+a) e
    apply h
    simpa only [sub_add_cancel] using h'
  exact ⟨f _ _ st.1,f _ _ st.2.1,f _ _ st.2.2⟩

theorem shifted_atom (a b k : Axis) : dot b (k-a) = dot (a+b) k := by
  have h : k-a=b ↔ k=a+b := by rw [sub_eq_iff_eq_add,add_comm b]
  simp only [dot,h]

theorem rebased (p : Dyad) (a x i j l k : Axis) :
    shift (x*(i-a)) (Triple.cross p (j-a) (l-a)) k =
      shift (x*i) (Triple.cross p j l) (k - (-(x+p.1+p.2)*a)) := by
  simp only [shift,Triple.cross,Pi.sub_apply,shifted_atom]
  rw [show x*(i-a)+(p.1*(j-a)+p.2*(l-a)) =
      -(x+p.1+p.2)*a+(x*i+(p.1*j+p.2*l)) by ring,
    show x*(i-a)+(p.1*(l-a)+p.2*(j-a)) =
      -(x+p.1+p.2)*a+(x*i+(p.1*l+p.2*j)) by ring]

theorem translate (p : Dyad) (t : Triad) (a x : Axis) :
    Triple.keyWave p (center t a) x =
      shift (-(x+p.1+p.2)*a) (Triple.keyWave p t x) := by
  funext k
  change Triple.keyWave p (center t a) x k =
      Triple.keyWave p t x (k - (-(x+p.1+p.2)*a))
  simp only [Triple.keyWave,center,Pi.add_apply,rebased]

theorem offset_times (a b : Axis) (u v : Packet) (k : Axis) :
    times (shift a u) (shift b v) k = times u v (k-(a+b)) := by
  let e : Axis ≃ Axis := ⟨fun t => t-a,fun t => t+a,
    fun t => sub_add_cancel t a,fun t => add_sub_cancel_right t a⟩
  unfold times
  apply Fintype.sum_equiv e
  intro i
  change u (i-a) * v (k-i-b) = u (i-a) * v (k-(a+b)-(i-a))
  rw [show k-i-b=k-(a+b)-(i-a) by ring]

/-- Convolution of the first key wave and the reflected second key wave. -/
@[expose] def beamPair (p r : Dyad) (t s : Triad) (x : Axis) : Packet :=
  times (Triple.keyWave p t x) (Triple.keyWave (reverse r) s (-x))

theorem recenter (p r : Dyad) (t s : Triad) (a x k : Axis) :
    beamPair p r (center t a) (center s a) x k =
      beamPair p r t s x (k-(r.1+r.2-p.1-p.2)*a) := by
  rw [beamPair,beamPair,translate,translate,offset_times]
  have e : -(x+p.1+p.2)*a + -(-x+(reverse r).1+(reverse r).2)*a =
      (r.1+r.2-p.1-p.2)*a := by simp only [reverse]; ring
  rw [e]

variable {p r : Dyad} {t s : Triad} {M : Finset Axis}

theorem stripped (h : flat (stroke p r t s M))
    (empty : (Triple.triple t ∩ Triple.triple s).card = 0) (k : Axis) :
    gather M (beamPair p r t s) k = 0 := by
  have e := Parity.exact_stroke h k
  have g := Finset.card_eq_zero.mp empty
  have z : gather (Triple.triple t ∩ Triple.triple s)
      (fun j => times (Triple.seed p t j) (Triple.seed (reverse r) s j)) k = 0 := by
    rw [g,gather,Finset.sum_empty]
  change 2 * gather M (beamPair p r t s) k - 11 * gather (Triple.triple t ∩ Triple.triple s)
      (fun j => times (Triple.seed p t j) (Triple.seed (reverse r) s j)) k = 0 at e
  rw [z,mul_zero,sub_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (by decide)

theorem all_digits (h : flat (stroke p r t s M))
    (empty : (Triple.triple t ∩ Triple.triple s).card = 0) (a : Axis) (n : ℕ) :
    (∑ x ∈ M, m n (beamPair p r (center t a) (center s a) x)) = 0 := by
  have e : gather M (beamPair p r (center t a) (center s a)) = 0 := by
    funext k
    change (∑ x ∈ M, beamPair p r (center t a) (center s a) x k) = 0
    simp only [recenter]
    exact stripped h empty _
  rw [← merge,e]
  simp [m]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
end
