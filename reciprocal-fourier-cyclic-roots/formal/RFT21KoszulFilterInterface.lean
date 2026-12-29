module

public import RFT21KoszulHomInterface

public section

/- Actual filtration by number of marked bits. Soft lower bounds
   suffice; homogeneous components and exterior-algebra quotients
   need not be introduced. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Koszul

/-- Number of true bits in a basis index. -/
@[expose] def grade : {n : ℕ} → Bits n → ℕ
  | 0, _ => 0
  | n+1, p =>
    let q : Bool × Bits n := p
    if q.1 = true then grade (n:=n) q.2 + 1 else grade (n:=n) q.2

variable {R : Type*} [CommRing R] {n k : ℕ}

/-- All coefficients below the specified degree vanish. -/
@[expose] def Above (k : ℕ) (z : Chain R n) : Prop := ∀ i : Bits n, grade i < k → z i = 0

theorem grade_le (i : Bits n) : grade i ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have step (p : Bool × Bits n) : grade (n:=n+1) p ≤ n+1 := by
      obtain ⟨b,j⟩ := p
      have h := ih j
      cases b with
      | false => exact Nat.le_succ_of_le h
      | true => exact Nat.succ_le_succ h
    exact step i

theorem beyond {z : Chain R n} (h : Above k z) (hk : n < k) : z = 0 :=
  funext fun i => h i (lt_of_le_of_lt (grade_le i) hk)

theorem empty (k : ℕ) : Above k (0 : Chain R n) := fun _ _ => rfl

theorem floor_zero (z : Chain R n) : Above 0 z := fun _i h => (Nat.not_lt_zero _ h).elim

theorem low {z : Chain R (n+1)} (h : Above k z) : Above k (lo z) :=
  fun i hi => h (false,i) hi

theorem upper {z : Chain R (n+1)} (h : Above (k+1) z) : Above k (hi z) :=
  fun i h' => h (true,i) (Nat.succ_lt_succ h')

theorem both {z : Chain R (n+1)} (l : Above (k+1) (lo z))
    (r : Above k (hi z)) : Above (k+1) z := by
  have step (p : Bool × Bits n) : grade (n:=n+1) p < k+1 → z p = 0 := by
    obtain ⟨b,i⟩ := p
    cases b with
    | false => exact l i
    | true =>
      change grade i + 1 < k + 1 → hi z i = 0
      exact fun h => r i (Nat.lt_of_succ_lt_succ h)
  exact step

theorem plus {x y : Chain R n} (h : Above k x) (g : Above k y) : Above k (x + y) := by
  intro i hi
  change x i + y i = 0
  rw [h i hi,g i hi,zero_add]

theorem minus {x y : Chain R n} (h : Above k x) (g : Above k y) : Above k (x - y) := by
  intro i hi
  change x i - y i = 0
  rw [h i hi,g i hi,sub_self]

theorem flip_sign {x : Chain R n} (h : Above k x) : Above k (-x) := by
  intro i hi
  change -x i = 0
  rw [h i hi,neg_zero]

theorem scale (a : R) {x : Chain R n} (h : Above k x) : Above k (a • x) := by
  intro i hi
  change a * x i = 0
  rw [h i hi,mul_zero]

theorem diff_above (f : Fin n → R) (z : Chain R n)
    (h : Above (k+1) z) : Above k (diff f z) := by
  induction n generalizing k with
  | zero => exact empty _
  | succ n ih =>
    cases k with
    | zero => exact floor_zero _
    | succ k =>
      apply both
      · rw [diff_lo]
        exact plus (ih (k:=k+1) (tail f) (lo z) (low h)) (scale _ (upper h))
      · rw [diff_hi]
        exact flip_sign (ih (k:=k) (tail f) (hi z) (upper h))

theorem hom_above (a : Fin n → R) (z : Chain R n)
    (h : Above k z) : Above (k+1) (hom a z) := by
  induction n generalizing k with
  | zero => exact empty _
  | succ n ih =>
    apply both
    · rw [hom_lo]
      exact ih (k:=k) (tail a) (lo z) (low h)
    · cases k with
      | zero => exact floor_zero _
      | succ k =>
        rw [hom_hi]
        exact minus (scale _ (low h)) (ih (k:=k) (tail a) (hi z) (upper h))

end Koszul
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
