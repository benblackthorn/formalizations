module

public import RFT41C14FourGap

public section

/- Exact dependence criterion on a marked long triple. The two coefficients at a doubled
frequency are the two physical equations, not one ordinary zero with a prescribed multiplicity.
-/
noncomputable section
namespace RF.T41.Fourteen.Rows.Four

variable {ψ : ℂ} {X Y M N : Finset I} {a b c d n u v : I}

/-- Sum of a finite subset of residues. -/
@[expose] def total (S : Finset I) : I := ∑ i ∈ S, i

/-- A triple containing the singleton at its mean. -/
@[expose] def Marked (M N : Finset I) : Prop :=
  M.card=3 ∧ N.card=1 ∧ N ⊆ M ∧ total M = 3*total N

theorem singleton (h : N.card=1) : ∃ n, N={n} := by
  obtain ⟨n,hn⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
  have emp : N.erase n = ∅ := by
    rw [← Finset.card_eq_zero,Finset.card_erase_of_mem hn,h]
  exact ⟨n,by rw [← Finset.insert_erase hn,emp]; rfl⟩

theorem at_singleton (M : Finset I) (n : I) :
    Marked M {n} ↔ M.card=3 ∧ n ∈ M ∧ total M=3*n := by
  simp [Marked,total]

theorem mark_slots (m3 : M.card=3) (hn : n ∈ M) :
    ∃ u v : I, u≠0 ∧ v≠0 ∧ u≠v ∧ M={n,n+u,n+v} := by
  have sz : (M.erase n).card=2 := by rw [Finset.card_erase_of_mem hn,m3]
  obtain ⟨a,b,ab,eq⟩ := Finset.card_eq_two.mp sz
  have an := (Finset.mem_erase.mp (show a ∈ M.erase n by rw [eq]; simp)).1
  have bn := (Finset.mem_erase.mp (show b ∈ M.erase n by rw [eq]; simp)).1
  refine ⟨a-n,b-n,sub_ne_zero.mpr an,sub_ne_zero.mpr bn,?_,?_⟩
  · intro e
    apply ab
    linear_combination e
  · rw [show n+(a-n)=a by ring,show n+(b-n)=b by ring,← eq,Finset.insert_erase hn]

theorem mark_total (hu : u≠0) (hv : v≠0) (uv : u≠v)
    (slots : M={n,n+u,n+v}) : total M=3*n ↔ u+v=0 := by
  have no : n ∉ ({n+u,n+v} : Finset I) := by
    have a : n≠n+u := fun h => hu (by linear_combination -h)
    have b : n≠n+v := fun h => hv (by linear_combination -h)
    simp [a,b]
  have dis : n+u ∉ ({n+v} : Finset I) := by simp [uv]
  rw [total,slots,Finset.sum_insert no,Finset.sum_insert dis,Finset.sum_singleton]
  constructor <;> intro e <;> linear_combination e

theorem pair_total (ab : a≠b) (Xab : X={a,b}) : total X=a+b := by
  rw [total,Xab,Finset.sum_insert (by simp [ab]),Finset.sum_singleton]

private theorem translate (hp : IsPrimitiveRoot ψ 7)
    (ab : a≠b) (Xab : X={a,b}) (f : I → ℂ)
    (z : rowSum ψ X f n=0) (w : I) :
    rowSum ψ X f (n+w) = (f a*wave ψ (a*n))*dyad ψ a b w := by
  rw [two_sum ab Xab] at z
  rw [two_sum ab Xab,mul_add,mul_add,join hp,join hp,dyad,
    RF.T41.Fourteen.Newton.JOne.short]
  linear_combination wave ψ (b*w) * z

private theorem first_live (hp : IsPrimitiveRoot ψ 7)
    (ab : a≠b) (Xab : X={a,b}) {f : I → ℂ}
    (z : rowSum ψ X f n=0) (nz : ∃ i ∈ X, f i≠0) :
    f a*wave ψ (a*n) ≠ 0 := by
  intro hf
  rw [two_sum ab Xab,hf,zero_add] at z
  have fa := (mul_eq_zero.mp hf).resolve_right (wave_ne hp _)
  have fb := (mul_eq_zero.mp z).resolve_right (wave_ne hp _)
  obtain ⟨i,hi,ne⟩ := nz
  rw [Xab] at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact ne fa
  · exact ne fb

private def give (ψ : ℂ) (a n : I) (z : ℂ) (i : I) :=
  (if i=a then z else -z)*wave ψ (-(i*n))

private theorem give_back (hp : IsPrimitiveRoot ψ 7) (a n : I) (z : ℂ) (i : I) :
    give ψ a n z i * wave ψ (i*n) = if i=a then z else -z := by
  rw [give,mul_assoc,← join hp,neg_add_cancel]
  simp [wave]

private theorem threshold (hp : IsPrimitiveRoot ψ 7) (ab : a≠b)
    (Xab : X={a,b}) (n : I) (z : ℂ) :
    rowSum ψ X (give ψ a n z) n=0 := by
  rw [two_sum ab Xab,give_back hp,give_back hp,ite_eq_left rfl,ite_eq_right ab.symm]
  ring

private theorem cross_signed (hp : IsPrimitiveRoot ψ 7)
    (ab : a≠b) (cd : c≠d) (Xab : X={a,b}) (Ycd : Y={c,d})
    (hu : u≠0) (slots : M={n,n+u,n+v}) :
    Signed ψ X Y M {n} ↔
      dyad ψ a b u * dyad ψ c d v = dyad ψ a b v * dyad ψ c d u := by
  constructor
  · rintro ⟨f,g,live,long,short⟩
    have h1 := long n (by simp [slots])
    have h2 := short n (by simp)
    have fx : rowSum ψ X f n=0 := by
      apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
      linear_combination h1 + h2
    have gy : rowSum ψ Y g n=0 := by
      apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
      linear_combination h1 - h2
    have eu := long (n+u) (by simp [slots])
    have ev := long (n+v) (by simp [slots])
    rw [translate hp ab Xab f fx,translate hp cd Ycd g gy] at eu ev
    rcases live with lf|lg
    · apply mul_left_cancel₀ (first_live hp ab Xab fx lf)
      linear_combination dyad ψ c d v * eu - dyad ψ c d u * ev
    · apply mul_left_cancel₀ (first_live hp cd Ycd gy lg)
      linear_combination dyad ψ a b u * ev - dyad ψ a b v * eu
  · intro h
    let f := give ψ a n (dyad ψ c d u)
    let g := give ψ c n (-dyad ψ a b u)
    have fx : rowSum ψ X f n=0 := threshold hp ab Xab _ _
    have gy : rowSum ψ Y g n=0 := threshold hp cd Ycd _ _
    have fa : f a*wave ψ (a*n) = dyad ψ c d u := by
      unfold f
      rw [give_back hp,ite_eq_left rfl]
    have gc : g c*wave ψ (c*n) = -dyad ψ a b u := by
      unfold g
      rw [give_back hp,ite_eq_left rfl]
    have ne : f a≠0 := by
      intro e
      rw [e,zero_mul] at fa
      exact dyad_ne hp cd hu fa.symm
    refine ⟨f,g,Or.inl ⟨a,by simp [Xab],ne⟩,?_,?_⟩
    · intro t ht
      rw [slots] at ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · rw [fx,gy,add_zero]
      · rw [translate hp ab Xab f fx,translate hp cd Ycd g gy,fa,gc]
        ring
      · rw [translate hp ab Xab f fx,translate hp cd Ycd g gy,fa,gc]
        linear_combination -h
    · intro t ht
      rw [Finset.mem_singleton.mp ht,fx,gy,sub_zero]

theorem centered_iff (hp : IsPrimitiveRoot ψ 7) (x2 : X.card=2) (y2 : Y.card=2)
    (ne : X≠Y) (m3 : M.card=3) (hn : n ∈ M) :
    Signed ψ X Y M {n} ↔ total X=total Y ∧ total M=3*n := by
  obtain ⟨a,b,ab,hx⟩ := Finset.card_eq_two.mp x2
  obtain ⟨c,d,cd,hy⟩ := Finset.card_eq_two.mp y2
  obtain ⟨u,v,hu,hv,uv,slots⟩ := mark_slots m3 hn
  rw [cross_signed hp ab cd hx hy hu slots,dyad_cross_iff hp ab cd hu hv uv,
      pair_total ab hx,pair_total cd hy,mark_total hu hv uv slots]
  constructor
  · rintro ⟨s,h|h|h⟩
    · subst c
      have eq := add_left_cancel s
      exact (ne (by rw [hx,hy,eq])).elim
    · subst d
      rw [add_comm c] at s
      have eq := add_left_cancel s
      apply False.elim
      apply ne
      rw [hx,hy,eq]
      ext i
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    · exact ⟨s,h⟩
  · exact fun h => ⟨h.1,Or.inr (Or.inr h.2)⟩

end RF.T41.Fourteen.Rows.Four
