module

public import RFT21KoszulFilterInterface
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import RFT21KoszulEnlargeInterface

public section

/- Cycles relative to an ideal. No representative or support
   assumption on representatives of quotient elements is needed. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Koszul

variable {R : Type*} [CommRing R] {n k : ℕ}

/-- Multiplication by the element is injective modulo the ideal. -/
@[expose] def RegularAt (J : Ideal R) (g : R) : Prop := ∀ t, g*t ∈ J → t ∈ J

/-- Every chain coefficient belongs to the ideal. -/
@[expose] def Inside (J : Ideal R) (z : Chain R n) : Prop := ∀ i, z i ∈ J

variable {J : Ideal R} {g : R}

theorem Inside.low {z : Chain R (n+1)} (h : Inside J z) : Inside J (lo z) :=
  fun i => h (false,i)

theorem Inside.high {z : Chain R (n+1)} (h : Inside J z) : Inside J (hi z) :=
  fun i => h (true,i)

theorem Inside.pair {z : Chain R (n+1)}
    (l : Inside J (lo z)) (r : Inside J (hi z)) : Inside J z := by
  have step (p : Bool × Bits n) : z p ∈ J := by
    obtain ⟨b,i⟩ := p
    cases b with
    | false => exact l i
    | true => exact r i
  exact step

theorem Inside.plus {x y : Chain R n} (h : Inside J x) (h' : Inside J y) :
    Inside J (x+y) := fun i => J.add_mem (h i) (h' i)

theorem Inside.minus {x y : Chain R n} (h : Inside J x) (h' : Inside J y) :
    Inside J (x-y) := fun i => J.sub_mem (h i) (h' i)

theorem Inside.neg {x : Chain R n} (h : Inside J x) : Inside J (-x) :=
  fun i => J.neg_mem (h i)

theorem Inside.scale (a : R) {x : Chain R n} (h : Inside J x) : Inside J (a • x) :=
  fun i => J.smul_mem a (h i)

theorem Inside.boundary (f : Fin n → R) (z : Chain R n) (h : Inside J z) :
    Inside J (diff f z) := by
  induction n with
  | zero => exact fun _ => J.zero_mem
  | succ n ih =>
    apply Inside.pair
    · rw [diff_lo]
      exact Inside.plus (ih _ _ h.low) (Inside.scale _ h.high)
    · rw [diff_hi]
      exact Inside.neg (ih _ _ h.high)

theorem Inside.homotopy (a : Fin n → R) (z : Chain R n) (h : Inside J z) :
    Inside J (hom a z) := by
  induction n with
  | zero => exact fun _ => J.zero_mem
  | succ n ih =>
    apply Inside.pair
    · rw [hom_lo]
      exact ih _ _ h.low
    · rw [hom_hi]
      exact Inside.minus (Inside.scale _ h.low) (ih _ _ h.high)

theorem choose_lift {z : Chain R n} (h : Inside (enlarge J g) z)
    (bound : Above k z) :
    ∃ t : Chain R n, Above k t ∧ Inside J (z - g • t) := by
  have pick (i : Bits n) : ∃ a : R, (grade i < k → a = 0) ∧ z i - g*a ∈ J := by
    by_cases small : grade i < k
    · refine ⟨0,fun _ => rfl,?_⟩
      rw [bound i small,mul_zero,sub_zero]
      exact J.zero_mem
    · obtain ⟨a,ha⟩ := (enlarge_iff J g _).mp (h i)
      exact ⟨a,fun hx => (small hx).elim,ha⟩
  exact ⟨fun i => Classical.choose (pick i),
    fun i => (Classical.choose_spec (pick i)).1,
    fun i => (Classical.choose_spec (pick i)).2⟩

end Koszul
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
