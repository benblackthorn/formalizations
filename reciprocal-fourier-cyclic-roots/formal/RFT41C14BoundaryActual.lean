module

public import RFT41C14BoundaryMove

public section

/- The right scale is nonzero because the original omitted row is
   an exact nonzero transform slot. The inverse keeps the factor 7. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

variable {M N Y Z : Layer} {w v l s : Slice}

variable {e d y z p a n b : K}

theorem Wire.moved_right (h : Wire q M N Y Z w v l s) (hq : IsPrimitiveRoot q 14)
    (sc : Scale Y Z e d y z) {i j : K} (ne : i ≠ j) (pair : Mᶜ = {i,j})
    (ip : p-a = i*d) (jp : p+a = j*d) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ t, onGrid e d (l+s) t = C * fan q (-p) a (t-1) := by
  let α := ψ q ((-i)*addr e d 1)*image q (l+s) i
  let β := ψ q ((-j)*addr e d 1)*image q (l+s) j
  have ni : i ∉ M := Finset.mem_compl.mp (by rw [pair]; simp)
  have nz : α ≠ 0 := mul_ne_zero (ψ_ne hq _) fun dead => ni ((h.wide i).mpr dead)
  have sum : α + β = 0 := by
    obtain ⟨x,y⟩ := h.missing _ sc.stop.1 sc.stop.2
    unfold α β
    rw [← h.right_pair hq ne pair,Pi.add_apply,x,y,add_zero,mul_zero]
  have neg : β = -α := by rw [← zero_sub]; exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans sum)
  have h7 : (7:ℂ) ≠ 0 := by norm_num
  refine ⟨α/7,div_ne_zero nz h7,?_⟩
  intro t
  have phi (k u : K) (key : u = k*d) :
      ψ q ((-k)*addr e d t) = ψ q ((-k)*addr e d 1) * ψ q ((-u)*(t-1)) := by
    rw [← ψ_add hq,key,addr,addr]
    congr 1
    ring
  apply mul_left_cancel₀ h7
  rw [onGrid,h.right_pair hq ne pair,phi i _ ip,phi j _ jp]
  calc
    _ = α*ψ q ((-(p-a))*(t-1)) + β*ψ q ((-(p+a))*(t-1)) := by
      unfold α β
      ring
    _ = 7*(α/7 * fan q (-p) a (t-1)) := by
      rw [neg,show -(p-a) = -p+a by ring,show -(p+a) = -p-a by ring,fan]
      ring

theorem Wire.moved_left (h : Wire q M N Y Z w v l s) (hq : IsPrimitiveRoot q 14)
    (sc : Scale Y Z e d y z) {i j : K} (ne : i ≠ j) (pair : N = {i,j})
    (ip : n+b = i*d) (jp : n-b = j*d) :
    ∃ D : ℂ, ∀ t, onGrid e d (image q v) t = D * fan q n b t := by
  let α := ψ q (i*e)*v i
  let β := ψ q (j*e)*v j
  have sum : α + β = 0 := by
    have r := h.both _ sc.start.1 sc.start.2
    rw [h.left_pair hq ne pair,addr,mul_zero,add_zero] at r
    exact r
  have neg : β = -α := by rw [← zero_sub]; exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans sum)
  refine ⟨α,?_⟩
  intro t
  have phi (k : K) : ψ q (k*addr e d t) = ψ q (k*e)*ψ q ((k*d)*t) := by
    rw [← ψ_add hq,addr,mul_add,mul_assoc]
  rw [onGrid,h.left_pair hq ne pair,phi i,phi j,fan,ip,jp]
  calc
    _ = α*ψ q ((i*d)*t) + β*ψ q ((j*d)*t) := by unfold α β; ring
    _ = _ := by rw [neg]; ring

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
