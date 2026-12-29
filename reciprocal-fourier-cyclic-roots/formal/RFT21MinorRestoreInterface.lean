module

public import RFT21MinorRowsInterface

public section

/- The missing primal coordinate is forced by a normalized
   annihilator relation. No inverse of any coordinate of the
   receiving algebra is used. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Minor
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {V : Submodule ℂ (ι → ℂ)} {e : ι}
variable {R : Type*} [CommRing R] [Algebra ℂ R]
variable {u r : Rest e → R}

/-- Negative weighted sum over the remaining coordinates. -/
@[expose] def last (e : ι) (a : ι → ℂ) (u : Rest e → R) : R :=
  -(∑ k : Rest e, a k.val • u k)

theorem restore_deleted (h : LinearRows (deleted e V) u r)
    (a : dual V) (one : a.val e = 1) :
    LinearRows V (place e (last e a.val u) u) (place e 0 r) := by
  constructor
  · intro c hc
    let b : ι → ℂ := c - c e • a.val
    have hb : b ∈ dual V := (dual V).sub_mem hc ((dual V).smul_mem _ a.property)
    have zero : b e = 0 := by simp [b,one]
    have z := h.left _ (restricted_off hb zero)
    have eq : (∑ k : Rest e, c k.val • u k) =
        c e • (∑ k : Rest e, a.val k.val • u k) := by
      simp only [trim,b,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_smul,
        Finset.sum_sub_distrib,smul_smul,Finset.smul_sum,sub_eq_zero] at z ⊢
      exact z
    rw [rest_sum e,placed]
    simp only [stayed,last,smul_neg]
    rw [eq,neg_add_cancel]
  · intro v
    rw [rest_sum e,placed,smul_zero,zero_add]
    simp only [stayed]
    exact h.right ⟨_,restricted_mem v⟩

theorem unflip {x d : ι → R} (h : LinearRows (dual V) d x) :
    LinearRows V x d := by
  have k := flip h
  rwa [double] at k

theorem restore_contracted (h : LinearRows (contracted e V) u r)
    (a : V) (one : a.val e = 1) :
    LinearRows V (place e 0 u) (place e (last e a.val r) r) := by
  have f : LinearRows (deleted e (dual V)) r u := unflip h
  let b : dual (dual V) := ⟨a.val,by rw [double]; exact a.property⟩
  exact unflip (V:=V) (restore_deleted f b one)

theorem forced {x d : ι → R} (h : LinearRows V x d)
    (a : dual V) (one : a.val e = 1) : x e = last e a.val (trim e x) := by
  have z := h.left a.val a.property
  rw [rest_sum e,one,one_smul] at z
  unfold last
  rw [← zero_sub]
  exact eq_sub_iff_add_eq.mpr z

theorem determined (col : spike e ∉ V) (hit : ∃ v : V, v.val e ≠ 0)
    {x d l t : ι → R} (h : LinearRows V x d) (g : LinearRows V l t)
    (hx : trim e x = trim e l) (hd : trim e d = trim e t) : x = l ∧ d = t := by
  obtain ⟨a,ha⟩ := dual_normalize col
  obtain ⟨v,hv⟩ := normalize hit
  let b : dual (dual V) := ⟨v.val,by rw [double]; exact v.property⟩
  constructor
  · refine determine e ?_ (fun k => congrFun hx k)
    rw [forced h a ha,forced g a ha,hx]
  · refine determine e ?_ (fun k => congrFun hd k)
    have hb : b.val e = 1 := hv
    rw [forced (flip h) b hb,forced (flip g) b hb,hd]

end Deletion.Minor
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
