module

public import RFT41C14SevenSingle

public section

/- Eliminate only the coefficient at the doubled row key. The shared endpoint e is not confused
with the hole h. Full forward wave and both signs are retained. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Fourteen.Newton
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity

variable {q ψ : ℂ} {X Y M N : Finset I} {h e i j a b y z : I}

/-- Two terms of a Fourier sum with the common centre removed. -/
@[expose] def tailCost (ψ : ℂ) (F : I → ℂ) (e i j t : I) :=
  F i * wave ψ ((i-e)*t) + F j * wave ψ ((j-e)*t)

/-- Centred transform minus twice the contribution from the two marked positions. -/
@[expose] def fee (ψ : ℂ) (F : I → ℂ) (e i j t : I) :=
  hat ψ F t * wave ψ (e*(-t))-2*tailCost ψ F e i j t

private theorem fee_scale (ψ d : ℂ) (F : I → ℂ) (e i j t : I) :
    fee ψ (fun x => d*F x) e i j t=d*fee ψ F e i j t := by
  unfold fee hat tailCost
  rw [scale_sum]
  ring

theorem fee_iff (hp : IsPrimitiveRoot ψ 7) (s : Single X Y h e i j)
    {F g : I → ℂ} (si : g i=F i) (sj : g j=F j) (t : I) :
    hat ψ F t=2*rowSum ψ Y g t ↔ fee ψ F e i j t=2*g e := by
  have key : e ∈ Y := s.raw.2.2.2.1
  have item : rowSum ψ Y g t =
      g e*wave ψ (e*t)+(g i*wave ψ (i*t)+g j*wave ψ (j*t)) := by
    calc
      _ = g e*wave ψ (e*t)+rowSum ψ (Y.erase e) g t := by
        exact (congrArg (fun T : Finset I => ∑ u ∈ T, g u*wave ψ (u*t))
          (Finset.insert_erase key)).symm.trans (Finset.sum_insert (by simp))
      _ = _ := by rw [two_sum s.ij s.short]
  have cost : rowSum ψ Y g t * wave ψ (e*(-t))=g e + tailCost ψ F e i j t := by
    rw [item,si,sj]
    simp only [tailCost,add_mul,mul_assoc,← join hp]
    rw [show e*t+e*(-t)=0 by ring,show i*t+e*(-t)=(i-e)*t by ring,
        show j*t+e*(-t)=(j-e)*t by ring,show wave ψ 0=1 by simp [wave],mul_one]
  rw [fee]
  constructor
  · intro a
    linear_combination wave ψ (e*(-t))*a + 2*cost
  · intro a
    apply mul_right_cancel₀ (wave_ne hp (e*(-t)))
    linear_combination a - 2*cost

theorem one_border (hq : IsPrimitiveRoot q 14)
    (s : Single X Y h e i j) (ab : a≠b) (miss : Mᶜ={a,b})
    (yz : y≠z) (short : N={y,z}) :
    Signed (-q) X Y M N ↔
      fee (-q) (basis (-q) h a b) e i j y=fee (-q) (basis (-q) h a b) e i j z := by
  have hp := seven_root hq
  have cap : (X ∩ Y).card ≤ N.card := by
    have nn : N.card=2 := Finset.card_eq_two.mpr ⟨y,z,yz,short⟩
    rw [s.common,Finset.card_singleton,nn]
    decide
  rw [packet_iff hq cap ab miss]
  constructor
  · rintro ⟨A,B,g,nz,off,neg⟩
    obtain ⟨hole,si,sj⟩ := (s.match_iff _ _).mp off
    obtain ⟨d,live,eq⟩ := basis_unique hp nz hole
    have cost (t : I) (ht : t ∈ N) :
        d * fee (-q) (basis (-q) h a b) e i j t = 2*g e := by
      have x := (fee_iff hp s si sj t).mp (neg t ht)
      rw [eq,fee_scale] at x
      exact x
    apply mul_left_cancel₀ live
    exact (cost y (by rw [short]; simp)).trans (cost z (by rw [short]; simp)).symm
  · intro eq
    let F := basis (-q) h a b
    let d := fee (-q) F e i j y / 2
    let g := fun x => if x=e then d else F x
    obtain ⟨_,_,_,ie,je⟩ := s.distinct
    have si : g i=F i := ite_eq_right ie
    have sj : g j=F j := ite_eq_right je
    refine ⟨wave (-q) (a*h),-wave (-q) (b*h),g,Or.inl (wave_ne hp _),
      (s.match_iff F g).mpr ⟨basis_zero hp h a b,si,sj⟩,?_⟩
    intro t ht
    apply (fee_iff hp s si sj t).mpr
    have fill : fee (-q) F e i j y=2*g e := by
      rw [show g e=d by simp [g]]
      unfold d
      ring
    rw [short] at ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with u|u
    · rw [u]; exact fill
    · rw [u]; exact eq.symm.trans fill

end RF.T41.Fourteen.Rows.Seven
