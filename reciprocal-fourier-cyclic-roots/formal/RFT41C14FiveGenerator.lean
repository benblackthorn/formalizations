module

public import RFT41C14FiveLine

public section

/- The generating line for five occupied keys against a long quartet. Positive Fourier matrix,
negative spectral atoms, no normalization by seven and no division by a wave difference. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Five
open RF.T41.Fourteen.Newton
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity

variable {ψ : ℂ} {P M : Finset I} {a b i j k : I}

/-- Two omitted positions in the first set and three in the second. -/
structure Frame (P M : Finset I) (a b i j k : I) : Prop where
  ab : a≠b
  ij : i≠j
  ik : i≠k
  jk : j≠k
  holes : Pᶜ = {a,b}
  missing : Mᶜ = {i,j,k}

theorem get_frame (p5 : P.card=5) (m4 : M.card=4) :
    ∃ a b i j k : I, Frame P M a b i j k := by
  have p : (Pᶜ : Finset I).card=2 := by
    rw [Finset.card_compl,p5,show Fintype.card I=7 by decide]
  have m : (Mᶜ : Finset I).card=3 := by
    rw [Finset.card_compl,m4,show Fintype.card I=7 by decide]
  obtain ⟨a,b,ab,H⟩ := Finset.card_eq_two.mp p
  obtain ⟨i,j,k,ij,ik,jk,C⟩ := Finset.card_eq_three.mp m
  exact ⟨a,b,i,j,k,ab,ij,ik,jk,H,C⟩

/-- Antisymmetric difference of waves for two positions. -/
@[expose] def wedge (ψ : ℂ) (a b j k : I) :=
  wave ψ (a*j+b*k) - wave ψ (a*k+b*j)

/-- Scalar multiple of a single negative-frequency wave. -/
@[expose] def atom (ψ : ℂ) (z : ℂ) (t x : I) := z * wave ψ (-(x*t))

/-- The shift is by the actual singleton key n. For the first spectral
term the two opposite coefficients use n-j and n-k, in that order. -/
@[expose] def gen (ψ : ℂ) (a b n i j k x : I) :=
  atom ψ (wedge ψ a b (n-j) (n-k)) i x +
  atom ψ (wedge ψ a b (n-k) (n-i)) j x +
  atom ψ (wedge ψ a b (n-i) (n-j)) k x

/-- Alternating sum over permutations of the three positions. -/
@[expose] def alt {R : Type} [CommRing R] (f : I → R) (a b x i j k : I) :=
  (f (a*j+b*k+x*i)-f (a*k+b*j+x*i)) +
  (f (a*k+b*i+x*j)-f (a*i+b*k+x*j)) +
  (f (a*i+b*j+x*k)-f (a*j+b*i+x*k))

theorem marked_value (hp : IsPrimitiveRoot ψ 7) (a b n i j k x : I) :
    gen ψ a b n i j k x * wave ψ (x*n) =
      alt (wave ψ) a b x (n-i) (n-j) (n-k) := by
  have shift (u : I) : wave ψ (x*(n-u)) =
      wave ψ (-(x*u)) * wave ψ (x*n) := by
    rw [← join hp,show x*(n-u)= -(x*u)+x*n by ring]
  simp only [gen,atom,wedge,alt,join hp,shift]
  ring

private theorem gen_off (hp : IsPrimitiveRoot ψ 7)
    (fr : Frame P M a b i j k) (n x : I) (off : x ∉ P) :
    gen ψ a b n i j k x=0 := by
  have miss := Finset.mem_compl.mpr off
  rw [fr.holes] at miss
  simp only [Finset.mem_insert,Finset.mem_singleton] at miss
  apply mul_right_cancel₀ (wave_ne hp (x*n))
  rw [marked_value hp,zero_mul]
  rcases miss with h|h <;> rw [h] <;> simp only [alt,join hp] <;> ring

/-- Positive evaluation of the negative-frequency atom. -/
private theorem atom_value (hp : IsPrimitiveRoot ψ 7) (z : ℂ) (i t : I) :
    rowSum ψ Finset.univ (atom ψ z i) t = if t=i then 7*z else 0 := by
  let f := fun x : I => wave ψ (x*(t-i))
  have base : rowSum ψ Finset.univ (atom ψ z i) t = z * (∑ x : I, f x) := by
    rw [rowSum,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [atom,mul_assoc,← join hp]
    unfold f
    rw [show -(x*i)+x*t=x*(t-i) by ring]
  rw [base]
  by_cases e : t=i
  · rw [ite_eq_left e]
    simp [f,e,wave,show Fintype.card I=7 by decide,mul_comm]
  · rw [ite_eq_right e]
    have ne : wave ψ (t-i) ≠ 1 := by
      simpa [show wave ψ 0=1 by simp [wave]] using distinct hp (sub_ne_zero.mpr e)
    have h : (∑ x : I, f x)*wave ψ (t-i) = ∑ x : I, f x := by
      rw [Finset.sum_mul]
      calc
        _ = ∑ x : I, f (x+1) := by
          refine Finset.sum_congr rfl ?_
          intro x _
          unfold f
          rw [add_mul,one_mul,join hp]
        _ = _ := Equiv.sum_comp (Equiv.addRight (1:I)) f
    have hz : (∑ x : I, f x)=0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
      rw [mul_sub,h,mul_one,sub_self,zero_mul]
    rw [hz,mul_zero]

theorem spectrum (hp : IsPrimitiveRoot ψ 7)
    (fr : Frame P M a b i j k) (n t : I) :
    rowSum ψ P (gen ψ a b n i j k) t =
      (if t=i then 7*wedge ψ a b (n-j) (n-k) else 0) +
      (if t=j then 7*wedge ψ a b (n-k) (n-i) else 0) +
      (if t=k then 7*wedge ψ a b (n-i) (n-j) else 0) := by
  rw [← trim ψ (gen ψ a b n i j k) (Finset.subset_univ P) (fun x _ hx => gen_off hp fr n x hx)]
  rw [← atom_value hp,← atom_value hp,← atom_value hp]
  simp only [rowSum,gen,add_mul,Finset.sum_add_distrib]

theorem long_zero (hp : IsPrimitiveRoot ψ 7)
    (fr : Frame P M a b i j k) (n : I) :
    ∀ t ∈ M, rowSum ψ P (gen ψ a b n i j k) t=0 := by
  intro t ht
  have miss : t ∉ Mᶜ := fun h => Finset.mem_compl.mp h ht
  rw [fr.missing] at miss
  have h1 : t≠i := by intro e; apply miss; rw [e]; simp
  have h2 : t≠j := by intro e; apply miss; rw [e]; simp
  have h3 : t≠k := by intro e; apply miss; rw [e]; simp
  simp [spectrum hp fr,h1,h2,h3]

private theorem coeff_distinct (ab : a≠b) (jk : j≠k) (n : I) :
    a*(n-j)+b*(n-k) ≠ a*(n-k)+b*(n-j) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro eq
  have h : (a-b)*(k-j)=0 := by linear_combination eq
  exact (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr jk.symm)) h

/-- A live coefficient of the spectrum is not divisible by two in
the global order, since the two exponents are distinct. -/
theorem odd_coeff (hp : IsPrimitiveRoot ψ 7) (ab : a≠b) (jk : j≠k) (n : I) :
    ¬ GloballyEven ψ (7*wedge ψ a b (n-j) (n-k)) := by
  intro bad
  have odd : InOrder ψ 7 := by simpa using integer_order ψ 7
  rw [mul_comm,wedge] at bad
  obtain ⟨w,hw,h⟩ := cancel_even_diff hp (coeff_distinct ab jk n) odd bad
  have m : InOrder ψ (-3) := by simpa using integer_order ψ (-3)
  exact one_odd hp ⟨w+(-3),hw.add m,by linear_combination h⟩

theorem spectral_odd (hp : IsPrimitiveRoot ψ 7) (fr : Frame P M a b i j k)
    (n : I) {t : I} (ht : t ∉ M) :
    ¬ GloballyEven ψ (rowSum ψ P (gen ψ a b n i j k) t) := by
  have miss := Finset.mem_compl.mpr ht
  rw [fr.missing] at miss
  simp only [Finset.mem_insert,Finset.mem_singleton] at miss
  rw [spectrum hp fr]
  rcases miss with h|h|h
  · rw [h]
    simpa [fr.ij,fr.ik] using odd_coeff hp fr.ab fr.jk n
  · rw [h]
    simpa [fr.ij.symm,fr.jk] using odd_coeff hp fr.ab fr.ik.symm n
  · rw [h]
    simpa [fr.ik.symm,fr.jk.symm] using odd_coeff hp fr.ab fr.ij n

theorem gen_live (hp : IsPrimitiveRoot ψ 7) (fr : Frame P M a b i j k)
    (n : I) : ∃ x ∈ P, gen ψ a b n i j k x≠0 := by
  have miss : i ∉ M := Finset.mem_compl.mp (by rw [fr.missing]; simp)
  by_contra! no
  apply spectral_odd hp fr n miss
  rw [zero_sum ψ no]
  exact ⟨0,by simpa using integer_order ψ 0,by ring⟩

theorem gen_integral (hp : IsPrimitiveRoot ψ 7) (a b n i j k x : I) :
    InOrder ψ (gen ψ a b n i j k x) := by
  have good (p r s : I) : InOrder ψ (atom ψ (wedge ψ a b p r) s x) := by
    rw [atom,wedge,sub_eq_add_neg]
    exact ((power_order ψ _).add ((power_order ψ _).neg hp)).mul (power_order ψ _) hp
  exact ((good (n-j) (n-k) i).add (good (n-k) (n-i) j)).add (good (n-i) (n-j) k)

end RF.T41.Fourteen.Rows.Five
