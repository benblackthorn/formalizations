module

public import Cyc22TinyMinors

public section

noncomputable section
namespace Cyc22Tiny11.Place
open scoped BigOperators Classical

variable {K : Type} [Field K] (P : Place K)

theorem two_zero (a b x y : F) (u v : K) (ab : a ≠ b) (xy : x ≠ y)
    (ha : entry P.z a x * u + entry P.z a y * v = 0)
    (hb : entry P.z b x * u + entry P.z b y * v = 0) :
    u = 0 ∧ v = 0 := by
  have cut : twoRows P.z a b x y * u = 0 := by
    calc
      _ = entry P.z b y * (entry P.z a x * u + entry P.z a y * v) -
          entry P.z a y * (entry P.z b x * u + entry P.z b y * v) := by
            unfold twoRows
            ring
      _ = 0 := by rw [ha,hb,mul_zero,mul_zero,sub_zero]
  have hu := (mul_eq_zero.mp cut).resolve_left (P.pair a b x y ab xy)
  have hv : entry P.z a y * v = 0 := by simpa only [hu,mul_zero,zero_add] using ha
  exact ⟨hu,(mul_eq_zero.mp hv).resolve_left (P.single a y)⟩

theorem three_zero (a b c x y z : F) (u v w : K)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ha : entry P.z a x * u + entry P.z a y * v + entry P.z a z * w = 0)
    (hb : entry P.z b x * u + entry P.z b y * v + entry P.z b z * w = 0)
    (hc : entry P.z c x * u + entry P.z c y * v + entry P.z c z * w = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have cut : threeRows P.z a b c x y z * u = 0 := by
    calc
      _ = twoRows P.z b c y z *
            (entry P.z a x * u + entry P.z a y * v + entry P.z a z * w) -
          twoRows P.z a c y z *
            (entry P.z b x * u + entry P.z b y * v + entry P.z b z * w) +
          twoRows P.z a b y z *
            (entry P.z c x * u + entry P.z c y * v + entry P.z c z * w) := by
              unfold threeRows twoRows
              ring
      _ = 0 := by simp only [ha,hb,hc,mul_zero,sub_zero,add_zero]
  have hu := (mul_eq_zero.mp cut).resolve_left (P.triple a b c x y z ab ac bc xy xz yz)
  refine ⟨hu,P.two_zero a b y z v w ab yz ?_ ?_⟩
  · simpa only [hu,mul_zero,zero_add] using ha
  · simpa only [hu,mul_zero,zero_add] using hb

end Cyc22Tiny11.Place
end
