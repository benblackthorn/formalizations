module

public import RFT41C14FiveBorder

public section

/- The only finite field splits here concern a single dimensionless residue, and the two
opposite offsets. Neither physical labels nor values of a complex root are evaluated. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Five
open RF.T41.Fourteen.Newton

variable {ψ : ℂ} {i j k m h u v : I}

/-- One offset is zero and the other is three up to sign. -/
@[expose] def Offset (u v : I) : Prop :=
  (u=0 ∧ (v=3 ∨ v= -3)) ∨ (v=0 ∧ (u=3 ∨ u= -3))

private theorem in_shell (hu : u≠1) (hu' : u≠ -1)
    (e : (u^2-1)+(v^2-1)=0) : Offset u v := by
  have no : ∀ x : I, x^2≠ -2 := by decide
  have two : ∀ x : I, x^2=2 → x=3 ∨ x= -3 := by decide
  have dich : ∀ x : I, x≠1 → x≠ -1 → x≠0 → x^2=2 ∨ x^2=4 := by decide
  by_cases z : u=0
  · refine Or.inl ⟨z,two v ?_⟩
    rw [z] at e
    linear_combination e
  · rcases dich u hu hu' z with a|a
    · have zero : v^2=0 := by linear_combination e - a
      have vz : v=0 := by
        rw [pow_two] at zero
        exact (mul_eq_zero.mp zero).elim id id
      exact Or.inr ⟨vz,two u a⟩
    · exact (no v (by linear_combination e - a)).elim

private theorem cubic_unit (o : Offset u v) : (u^3-u)+(v^3-v) ≠ 0 := by
  rcases o with ⟨a,b|b⟩|⟨a,b|b⟩ <;> rw [a,b] <;> decide

/-- The cubic and quartic moments at the *original* keys. Both
the hole gap and all three omitted long differences are nonzero.
The vanishing mass permits global lifting. -/
theorem shell_necessary (hp : IsPrimitiveRoot ψ 7)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (hn : h≠0)
    (hu : u≠1) (hu' : u≠ -1)
    (e : alt (wave ψ) (m-h) (m+h) (m+h*u) i j k +
      alt (wave ψ) (m-h) (m+h) (m+h*v) i j k=0) :
    Offset u v ∧ i+j+k=0 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have V : vand i j k≠0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ij.symm) (sub_ne_zero.mpr ik.symm))
      (sub_ne_zero.mpr jk.symm)
  have nz : 2*h^3*vand i j k≠0 :=
    mul_ne_zero (mul_ne_zero (by decide : (2:I)≠0) (pow_ne_zero 3 hn)) V
  have t3 := van_moment hp e 3
  rw [third,third] at t3
  have row (x : I) : vand (m-h) (m+h) (m+h*x) = 2*h^3*(x^2-1) := by
    unfold vand
    ring
  rw [row,row] at t3
  have sum : (u^2-1)+(v^2-1)=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (3:I)≠0) nz)
    linear_combination t3
  have offset := in_shell hu hu' sum
  refine ⟨offset,?_⟩
  have t4 := van_moment hp e 4
  rw [fourth,fourth,row,row] at t4
  have z : (4*(2*h^3*vand i j k)) *
      ((3*m*((u^2-1)+(v^2-1)) + h*((u^3-u)+(v^3-v)))*(i+j+k))=0 := by
    linear_combination t4
  rw [sum,mul_zero,zero_add] at z
  have p := (mul_eq_zero.mp z).resolve_left (mul_ne_zero (by decide : (4:I)≠0) nz)
  exact (mul_eq_zero.mp p).resolve_left (mul_ne_zero hn (cubic_unit offset))

/-- Orient a distinct, nonzero centered triple by its first point.
The other two normalized ratios 2,4 are unordered here. -/
theorem triple_ratio (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (i0 : i≠0) (j0 : j≠0) (k0 : k≠0) (sum : i+j+k=0) :
    (j=2*i ∧ k=4*i) ∨ (j=4*i ∧ k=2*i) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let t := j/i
  have jt : j=t*i := (div_mul_cancel₀ j i0).symm
  have h0 : t≠0 := by intro e; rw [e,zero_mul] at jt; exact j0 jt
  have h1 : t≠1 := by intro e; rw [e,one_mul] at jt; exact ij jt.symm
  have hm : t≠ -1 := by
    intro e
    rw [e] at jt
    exact k0 (by linear_combination sum - jt)
  have hn : t≠ -2 := by
    intro e
    rw [e] at jt
    exact ik (by linear_combination jt - sum)
  have hl : 2*t≠ -1 := by
    intro e
    exact jk (by linear_combination 2*jt + i*e - sum)
  have two : ∀ x : I, x≠0 → x≠1 → x≠ -1 → x≠ -2 → 2*x≠ -1 →
      x=2 ∨ x=4 := by decide
  have seven : (7:I)*i=0 := by rw [show (7:I)=0 by decide,zero_mul]
  rcases two t h0 h1 hm hn hl with u|u
  · rw [u] at jt
    exact Or.inl ⟨jt,by linear_combination sum - jt - seven⟩
  · rw [u] at jt
    exact Or.inr ⟨jt,by linear_combination sum - jt - seven⟩

end RF.T41.Fourteen.Rows.Five
