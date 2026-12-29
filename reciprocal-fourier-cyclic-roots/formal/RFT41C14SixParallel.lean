module

public import RFT41C14SixTripleGuard

public section

/- Once the mean is fixed, singularity of the two signed short rows forces a COMMON equal pair
of omitted frequencies. The argument allows either one of the two rows to be zero. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton RF.T41.Fourteen.Rows.Four

variable {ψ : ℂ} {P M Y : Finset I} {h i j k t n p : I}

theorem repeated_cube {a b c : I} (na : a≠0) (nb : b≠0) (nc : c≠0) :
    a^3=c^3 ∨ b^3=c^3 ∨ a^3=b^3 := by
  have ac : a^3=c^3 ∨ a^3+c^3=0 := by
    have ea : a^6=1 := ZMod.pow_card_sub_one_eq_one na
    have ec : c^6=1 := ZMod.pow_card_sub_one_eq_one nc
    have z : (a^3-c^3)*(a^3+c^3)=0 := by linear_combination ea - ec
    exact (mul_eq_zero.mp z).imp sub_eq_zero.mp id
  have bc : b^3=c^3 ∨ b^3+c^3=0 := by
    have eb : b^6=1 := ZMod.pow_card_sub_one_eq_one nb
    have ec : c^6=1 := ZMod.pow_card_sub_one_eq_one nc
    have z : (b^3-c^3)*(b^3+c^3)=0 := by linear_combination eb - ec
    exact (mul_eq_zero.mp z).imp sub_eq_zero.mp id
  rcases ac with e|e
  · exact .inl e
  rcases bc with f|f
  · exact .inr (.inl f)
  exact .inr (.inr (by linear_combination e - f))

theorem common_parallel {a b c d : ℂ}
    (ab : a=0 ∨ b=0 ∨ a=b) (cd : c=0 ∨ d=0 ∨ c=d) (det : a*d=b*c) :
    (a=0 ∧ c=0) ∨ (b=0 ∧ d=0) ∨ (a=b ∧ c=d) := by
  by_cases ha : a=0
  · by_cases hb : b=0
    · rcases cd with e|e|e
      · exact .inl ⟨ha,e⟩
      · exact .inr (.inl ⟨hb,e⟩)
      · exact .inr (.inr ⟨ha.trans hb.symm,e⟩)
    · rw [ha,zero_mul] at det
      exact .inl ⟨ha,(mul_eq_zero.mp det.symm).resolve_left hb⟩
  by_cases hb : b=0
  · rw [hb,zero_mul] at det
    exact .inr (.inl ⟨hb,(mul_eq_zero.mp det).resolve_left ha⟩)
  have eq := (ab.resolve_left ha).resolve_left hb
  rw [← eq] at det
  exact .inr (.inr ⟨eq,mul_left_cancel₀ ha det.symm⟩)

/-- Partial Fourier sum of the wave difference over the second layer. -/
@[expose] def columnSum (ψ : ℂ) (Y : Finset I) (h i k t : I) :=
  rowSum ψ Y (atom ψ h i k) t

theorem column_cancel (hp : IsPrimitiveRoot ψ 7) (y3 : Y.card=3)
    (out : h ∉ Y) (mid : (∑ x ∈ Y,x)=3*h)
    (ik : i≠k) (ti : t≠i) (tk : t≠k) :
    columnSum ψ Y h i k t = 0 ↔ (t-i)^3=(t-k)^3 := by
  rw [columnSum,zero_image hp ti tk,exact_image3 y3 out ik ti tk]
  exact ⟨And.right,fun e => ⟨mid,e⟩⟩

theorem column_agree (hp : IsPrimitiveRoot ψ 7) (y3 : Y.card=3)
    (out : h ∉ Y) (mid : (∑ x ∈ Y,x)=3*h)
    (ij : i≠j) (ti : t≠i) (tj : t≠j) (k : I) :
    columnSum ψ Y h i k t = columnSum ψ Y h j k t ↔ (t-i)^3=(t-j)^3 := by
  have e : columnSum ψ Y h i k t - columnSum ψ Y h j k t =
      columnSum ψ Y h i j t := by
    simp only [columnSum,atom_sum hp]
    ring
  rw [← sub_eq_zero,e,column_cancel hp y3 out mid ij ti tj]

theorem column_parallel (hp : IsPrimitiveRoot ψ 7) (y3 : Y.card=3)
    (out : h ∉ Y) (mid : (∑ x ∈ Y,x)=3*h)
    (g : Gaps M i j k) (mt : t ∈ M) :
    columnSum ψ Y h i k t=0 ∨ columnSum ψ Y h j k t=0 ∨
    columnSum ψ Y h i k t=columnSum ψ Y h j k t := by
  have ti : t≠i := fun e => g.out.1 (e ▸ mt)
  have tj : t≠j := fun e => g.out.2.1 (e ▸ mt)
  have tk : t≠k := fun e => g.out.2.2 (e ▸ mt)
  rw [column_cancel hp y3 out mid g.ik ti tk,column_cancel hp y3 out mid g.jk tj tk,
    column_agree hp y3 out mid g.ij ti tj]
  exact repeated_cube (sub_ne_zero.mpr ti) (sub_ne_zero.mpr tj) (sub_ne_zero.mpr tk)

theorem common_omissions (hp : IsPrimitiveRoot ψ 7) (y3 : Y.card=3)
    (one : Pᶜ={h}) (out : h ∉ Y) (mid : (∑ x ∈ Y,x)=3*h)
    (g : Gaps M i j k) (mn : n ∈ M) (mp : p ∈ M)
    (zero : borderDet ψ P Y h i j k n p=0) :
    ∃ a b : I, a ∈ Mᶜ ∧ b ∈ Mᶜ ∧ a≠b ∧
      (n-a)^3=(n-b)^3 ∧ (p-a)^3=(p-b)^3 := by
  have det := (both_live hp one g mn mp).mp zero
  have par := common_parallel (column_parallel hp y3 out mid g mn)
    (column_parallel hp y3 out mid g mp) det
  have ni : n≠i := fun e => g.out.1 (e ▸ mn)
  have nj : n≠j := fun e => g.out.2.1 (e ▸ mn)
  have nk : n≠k := fun e => g.out.2.2 (e ▸ mn)
  have pi' : p≠i := fun e => g.out.1 (e ▸ mp)
  have pj : p≠j := fun e => g.out.2.1 (e ▸ mp)
  have pk : p≠k := fun e => g.out.2.2 (e ▸ mp)
  have ai := Finset.mem_compl.mpr g.out.1
  have aj := Finset.mem_compl.mpr g.out.2.1
  have ak := Finset.mem_compl.mpr g.out.2.2
  rcases par with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact ⟨i,k,ai,ak,g.ik,(column_cancel hp y3 out mid g.ik ni nk).mp a,
      (column_cancel hp y3 out mid g.ik pi' pk).mp b⟩
  · exact ⟨j,k,aj,ak,g.jk,(column_cancel hp y3 out mid g.jk nj nk).mp a,
      (column_cancel hp y3 out mid g.jk pj pk).mp b⟩
  · exact ⟨i,j,ai,aj,g.ij,(column_agree hp y3 out mid g.ij ni nj k).mp a,
      (column_agree hp y3 out mid g.ij pi' pj k).mp b⟩

end RF.T41.Fourteen.Rows.Six
