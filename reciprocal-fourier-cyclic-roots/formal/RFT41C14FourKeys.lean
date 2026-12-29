module

public import RFT41C14FourOutside

public section

/- Remove only the common monomial from a long row; the singleton may have arbitrary physical
signs. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Four

/-- Partial Fourier sum over the selected residues. -/
@[expose] def rowSum (ψ : ℂ) (P : Finset I) (f : I → ℂ) (t : I) : ℂ :=
  ∑ i ∈ P, f i * wave ψ (i*t)

theorem wave_ne {ψ : ℂ} (hp : IsPrimitiveRoot ψ 7) (i : I) :
    wave ψ i ≠ 0 := pow_ne_zero _ (hp.ne_zero (by decide))

private theorem normalize {ψ : ℂ} (hp : IsPrimitiveRoot ψ 7)
    {P : Finset I} {r h : I} {e : ℕ} (hn : h ≠ 0) (he : e=3 ∨ e=4)
    (hs : P = {r,r+h,r+2*h,r+(e:I)*h}) (f : I → ℂ) (t : I) :
    rowSum ψ P f t = 0 ↔ f r + f (r+h)*wave ψ (h*t) +
      f (r+2*h)*(wave ψ (h*t))^2 + f (r+(e:I)*h)*(wave ψ (h*t))^e = 0 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have dif {i j : I} (ne : i≠j) : r+i*h ≠ r+j*h :=
    fun eq => ne (mul_right_cancel₀ hn (add_left_cancel eq))
  have e0 : (0:I) ≠ e := by rcases he with rfl|rfl <;> decide
  have e1 : (1:I) ≠ e := by rcases he with rfl|rfl <;> decide
  have e2 : (2:I) ≠ e := by rcases he with rfl|rfl <;> decide
  have d01 : r ≠ r+h := by simpa using dif (by decide : (0:I) ≠ 1)
  have d02 : r ≠ r+2*h := by simpa using dif (by decide : (0:I) ≠ 2)
  have d0e : r ≠ r+(e:I)*h := by simpa using dif e0
  have d12 : r+h ≠ r+2*h := by simpa using dif (by decide : (1:I) ≠ 2)
  have d1e : r+h ≠ r+(e:I)*h := by simpa using dif e1
  have d2e := dif e2
  have n0 : r ∉ ({r+h,r+2*h,r+(e:I)*h} : Finset I) := by simp [d01,d02,d0e]
  have n1 : r+h ∉ ({r+2*h,r+(e:I)*h} : Finset I) := by simp [d12,d1e]
  have n2 : r+2*h ∉ ({r+(e:I)*h} : Finset I) := by simp [d2e]
  have pw (k : ℕ) :
      wave ψ ((r+(k:I)*h)*t) = wave ψ (r*t) * (wave ψ (h*t))^k := by
    rw [add_mul,mul_assoc,join hp,power_key ψ hp.pow_eq_one]
  have pw1 : wave ψ ((r+h)*t) = wave ψ (r*t)*wave ψ (h*t) := by
    simpa using pw 1
  have pw2 : wave ψ ((r+2*h)*t) = wave ψ (r*t)*(wave ψ (h*t))^2 := by
    simpa using pw 2
  have eq : rowSum ψ P f t = wave ψ (r*t) *
      (f r + f (r+h)*wave ψ (h*t) + f (r+2*h)*(wave ψ (h*t))^2 +
       f (r+(e:I)*h)*(wave ψ (h*t))^e) := by
    rw [rowSum,hs,Finset.sum_insert n0,Finset.sum_insert n1,Finset.sum_insert n2,
      Finset.sum_singleton,pw1,pw2,pw e]
    ring
  rw [eq,mul_eq_zero]
  exact ⟨fun g => g.resolve_left (wave_ne hp _),Or.inr⟩

/-- Every sign is kept on the actual key it belongs to. The product
h*t is a common reindexing, not an assumption about the placement of t. -/
theorem outside_four {ψ : ℂ} (hp : IsPrimitiveRoot ψ 7)
    {P M : Finset I} (p4 : P.card=4) (m3 : M.card=3) {n : I} (out : n ∉ M)
    (f ε : I → ℂ) (sign : ∀ i, ε i=1 ∨ ε i= -1)
    (long : ∀ t ∈ M, rowSum ψ P f t=0)
    (short : rowSum ψ P (fun i => ε i*f i) n=0) :
    ∀ i ∈ P, f i=0 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨r,h,e,hn,he,hs⟩ := affine_four P p4
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp m3
  have an : a≠n := by intro w; apply out; rw [← w]; simp
  have bn : b≠n := by intro w; apply out; rw [← w]; simp
  have cn : c≠n := by intro w; apply out; rw [← w]; simp
  have dif {i j : I} (ne : i≠j) : h*i ≠ h*j := fun eq => ne (mul_left_cancel₀ hn eq)
  have van (t : I) (ht : t ∈ ({a,b,c} : Finset I)) :=
    (normalize hp hn he hs f t).mp (long t ht)
  have last := (normalize hp hn he hs (fun i => ε i*f i) n).mp short
  obtain ⟨a0,b0,c0,d0⟩ := outside_block hp he (dif ab) (dif ac) (dif an)
    (dif bc) (dif bn) (dif cn) (sign r) (sign (r+h)) (sign (r+2*h)) (sign (r+(e:I)*h))
    (van a (by simp)) (van b (by simp)) (van c (by simp)) last
  intro i hi
  rw [hs] at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact a0
  · exact b0
  · exact c0
  · exact d0

end RF.T41.Fourteen.Rows.Four
