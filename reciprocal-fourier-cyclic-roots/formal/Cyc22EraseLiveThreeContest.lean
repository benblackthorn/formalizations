module

public import Cyc22EraseLiveThreeHigh

public section

/- If M has two slots both have nonzero weight and these weights cancel
   exactly. Thus each of the three centered tests gives an equality. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
open scoped BigOperators Classical
open First (flat)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Triad centered at its own mean. -/
@[expose] def core (t : Triad) := center t (mean t)
/-- Nonzero opposite weights with three matching upper moment expressions. -/
@[expose] def fiveChecks (r : Dyad) (t s : Triad) (u v : Axis) : Prop :=
  pad P r u ≠ 0 ∧ pad P r u + pad P r v = 0 ∧
  upperE P r t s u = upperE P r t s v ∧
  upperJ P r t s u = upperJ P r t s v ∧
  upperD P r t s u = upperD P r t s v

theorem normalized_e2 {t : Triad} (sep : Separate t) (ct : mass t = 0) : e2 t ≠ 0 := by
  have e : t.2.2 = -(t.1+t.2.1) := by
    calc
      _ = mass t - (t.1+t.2.1) := by unfold mass; ring
      _ = _ := by rw [ct,zero_sub]
  have p : e2 t = -(t.1^2+t.1*t.2.1+t.2.1^2) := by simp only [e2,e]; ring
  have f : ∀ a b : Axis, -(a^2+a*b+b^2) = 0 → a=b := by decide
  intro bad
  exact sep.1 (f _ _ (p.symm.trans bad))

variable {r : Dyad} {M : Finset Axis} {t s : Triad} {u v y : Axis}

theorem on_pair (ne : u ≠ v) (mu : M = {u,v})
    (nz : pad P r u ≠ 0) (bal : pad P r u + pad P r v = 0)
    (n : ℕ) (d : Axis) (unit : d ≠ 0) (f : Axis → Axis)
    (form : ∀ x, m n (beamPair P r t s x) = d * (pad P r x * f x))
    (zero : (∑ x ∈ M, m n (beamPair P r t s x)) = 0) : f u = f v := by
  rw [mu,Finset.sum_insert (show u ∉ ({v}:Finset Axis) by simp [ne]),
    Finset.sum_singleton,form,form] at zero
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (mul_ne_zero unit nz)
  calc
    _ = (d*(pad P r u*f u)+d*(pad P r v*f v)) - d* (pad P r u+pad P r v)*f v := by ring
    _ = _ := by rw [zero,bal]; ring

theorem contest (ne : u ≠ v) (mu : M = {u,v}) (legal : Legal r M y s)
    (h : flat (stroke P r (I y) s M))
    (empty : (Triple.triple (I y) ∩ Triple.triple s).card = 0)
    (eq : mass (I y) = mass s) (zero : rho P r M = 0) :
    fiveChecks r (core (I y)) (core s) u v := by
  have mem : u ∈ M := by rw [mu]; simp
  have p := pair_nonzero (x := u) (p := P) (fun e => Finset.disjoint_left.mp legal.pm e mem)
  have z := pair_nonzero (x := u) (p := r) (fun e => Finset.disjoint_left.mp legal.qm e mem)
  have nz : pad P r u ≠ 0 := mul_ne_zero p z
  rw [rho,mu,Finset.sum_insert (show u ∉ ({v}:Finset Axis) by simp [ne]),
    Finset.sum_singleton] at zero
  have bal : pad P r u + pad P r v = 0 := zero
  have d : mean (I y) = mean s := by rw [mean,mean,eq]
  have kill (n : ℕ) : (∑ x ∈ M, m n (beamPair P r (core (I y)) (core s) x)) = 0 := by
    unfold core
    rw [← d]
    exact all_digits h empty _ n
  have a : gain P (core (I y)) ≠ 0 :=
    gain_ne (by decide) (keep_separate legal.first _)
  have b : gain r (core s) ≠ 0 :=
    gain_ne legal.distinct (keep_separate legal.last _)
  have units (c : Axis) (hc : c ≠ 0) : c * gain P (core (I y)) * gain r (core s) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc a) b
  have f := high (centered (I y)) (centered s) P r
  exact ⟨nz,bal,
    on_pair ne mu nz bal 8  _ (units 840 (by decide)) _ (fun x => (f x).1) (kill 8),
    on_pair ne mu nz bal 9  _ (units 756 (by decide)) _ (fun x => (f x).2.1) (kill 9),
    on_pair ne mu nz bal 10 _ (units (-1260) (by decide)) _ (fun x => (f x).2.2) (kill 10)⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
end
