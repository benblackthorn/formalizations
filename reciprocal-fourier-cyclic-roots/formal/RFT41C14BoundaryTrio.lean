module

public import RFT41C14BoundarySecond

public section

/- The centered second moment classifies the triple up to order.
   All arithmetic here is on the original seven keys. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

theorem two_keys (Z : Layer) (size : Z.card = 2) :
    ∃ i j : K, i ≠ j ∧ Z = {i,j} := by
  let e : Fin 2 ≃ ↥Z := (Fintype.equivFinOfCardEq ((Fintype.card_coe Z).trans size)).symm
  refine ⟨(e 0).val,(e 1).val,fun h => (by decide : (0 : Fin 2) ≠ 1)
    (e.injective (Subtype.ext h)),?_⟩
  ext u
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hit
    obtain ⟨k,hk⟩ := e.surjective ⟨u,hit⟩
    have z : k = 0 ∨ k = 1 := by omega
    rcases z with rfl|rfl
    · exact Or.inl (congrArg Subtype.val hk.symm)
    · exact Or.inr (congrArg Subtype.val hk.symm)
  · rintro (rfl|rfl)
    · exact (e 0).property
    · exact (e 1).property

theorem three_keys (Z : Layer) (size : Z.card = 3) :
    ∃ i j k : K, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Z = {i,j,k} := by
  let e : Fin 3 ≃ ↥Z := (Fintype.equivFinOfCardEq ((Fintype.card_coe Z).trans size)).symm
  have f : Function.Injective (fun i => (e i).val) :=
    fun _ _ eq => e.injective (Subtype.ext eq)
  refine ⟨(e 0).val,(e 1).val,(e 2).val,fun z => (by decide : (0:Fin 3) ≠ 1) (f z),
    fun z => (by decide : (0:Fin 3) ≠ 2) (f z),fun z => (by decide : (1:Fin 3) ≠ 2) (f z),?_⟩
  ext u
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hit
    obtain ⟨k,hk⟩ := e.surjective ⟨u,hit⟩
    have z : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases z with rfl|rfl|rfl
    · exact Or.inl (congrArg Subtype.val hk.symm)
    · exact Or.inr (Or.inl (congrArg Subtype.val hk.symm))
    · exact Or.inr (Or.inr (congrArg Subtype.val hk.symm))
  · rintro (rfl|rfl|rfl)
    · exact (e 0).property
    · exact (e 1).property
    · exact (e 2).property

theorem has_mean (Z : Layer) (size : Z.card = 3) :
    ∃ m : K, (∑ t ∈ Z,(t-m)) = 0 := by
  let s := ∑ t ∈ Z,t
  refine ⟨5*s,?_⟩
  rw [Finset.sum_sub_distrib,Finset.sum_const,size,nsmul_eq_mul]
  change s - 3 * (5*s) = 0
  rw [← mul_assoc,show (3:K)*5 = 1 by decide,one_mul,sub_self]

private theorem ratio (x y z : K) (first : x + (y+z) = 0)
    (second : x^2 + (y^2+z^2) = 0) :
    (y = 2*x ∧ z = 4*x) ∨ (y = 4*x ∧ z = 2*x) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have k : (7:K) = 0 := by decide
  have r : 2 * ((y-2*x)*(y-4*x)) = 0 := by
    calc
      _ = (x^2 + (y^2+z^2)) + (x+(y+z))*(x+y-z) + 7*(2*x*(x-y)) := by ring
      _ = 0 := by rw [first,second,k]; ring
  have d := (mul_eq_zero.mp r).resolve_left (by decide)
  have zz : z = (2*x + 4*x) - y := by
    calc
      _ = (x + (y+z)) - x - y := by ring
      _ = (2*x+4*x) - y - 7*x := by rw [first]; ring
      _ = _ := by rw [k]; ring
  rcases mul_eq_zero.mp d with h|h
  · exact Or.inl ⟨sub_eq_zero.mp h,by rw [zz,sub_eq_zero.mp h]; ring⟩
  · exact Or.inr ⟨sub_eq_zero.mp h,by rw [zz,sub_eq_zero.mp h]; ring⟩

theorem centered_triple (Z : Layer) (m : K) (size : Z.card = 3)
    (c : (∑ t ∈ Z,(t-m)) = 0) (w : (∑ t ∈ Z,(t-m)^2) = 0) :
    ∃ δ : K, δ ≠ 0 ∧ ∀ f : K → ℂ,
      (∑ t ∈ Z, f (t-m)) = f δ + (f (2*δ) + f (4*δ)) := by
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := three_keys Z size
  have ne : i ∉ ({j,k}:Layer) := by simp [ij,ik]
  have n : j ∉ ({k}:Layer) := by simp [jk]
  rw [Finset.sum_insert ne,Finset.sum_insert n,Finset.sum_singleton] at c w
  have r := ratio _ _ _ c w
  refine ⟨i-m,?_,?_⟩
  · intro zero
    have eq : j-m = 0 := by
      rcases r with u|u <;> rw [u.1,zero,mul_zero]
    exact ij ((sub_eq_zero.mp zero).trans (sub_eq_zero.mp eq).symm)
  · intro f
    rw [Finset.sum_insert ne,Finset.sum_insert n,Finset.sum_singleton]
    rcases r with u|u <;> rw [u.1,u.2]; ring

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
