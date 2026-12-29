module

public import Cyc22FixtureMomentPhase

public section

/- A literal annihilator is extended by zero to ZMod 22. We do
not assume its support fills every selected row. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover.Moment

variable {K : Type} [Field K] [CharZero K] {q : K} {v : G → K} {w : Mask}

/-- Supported left relation vanishing on the selected twenty-two-site columns. -/
structure Left22 (q : K) (w : Mask) (v : G → K) : Prop where
  off : ∀ i, i ∉ w.1 → v i=0
  van : ∀ k ∈ w.2, (∑ i : G, v i * q^(i.val*k.val))=0

/-- Translated parity amplitude with a compensating wave factor. -/
@[expose] def amplitude (q : K) (v : G → K) (b : Bool) (r c t : F) : K :=
  v (place b (t+r))*wave (-q) (t*c)

/-- Signed contribution of the isolated site on the opposite parity. -/
def single (v : G → K) (b e : Bool) (r : F) : K :=
  sign K true e * v (place (!b) r)

/-- Parity sign times the wave of the scaled translation. -/
def scalar (q : K) (b f : Bool) (r u : F) : K :=
  sign K b f * wave (-q) (r*u)

omit [CharZero K] in
private theorem major_sum (hq : IsPrimitiveRoot q 22) (v : G → K)
    (b f : Bool) (r d c j : F) :
    (∑ i : F, v (place b i)*q^((place b i).val*(place f (line d c j)).val)) =
      scalar q b f r (line d c j) *
        forward (root q d) (amplitude q v b r c) j := by
  let g := fun i : F => v (place b i)*q^((place b i).val*(place f (line d c j)).val)
  calc
    _ = ∑ t : F, g ((Equiv.addRight r) t) :=
      (Equiv.sum_comp (Equiv.addRight r) g).symm
    _ = _ := by
      rw [forward,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      change v (place b (t+r))*q^((place b (t+r)).val*(place f (line d c j)).val) = _
      rw [entry hq,strip_phase hq,amplitude,scalar]
      ring

omit [CharZero K] in
private theorem singleton_off (hv : Left22 q w v) {b : Bool} {r : F}
    (hsingle : sheet w.1 (!b) = {r}) (i : F) (ne : i ≠ r) :
    v (place (!b) i) = 0 := by
  apply hv.off
  rw [← sheet_mem,hsingle,Finset.mem_singleton]
  exact ne

omit [CharZero K] in
private theorem minor_sum (hq : IsPrimitiveRoot q 22) (hv : Left22 q w v)
    {b : Bool} {r : F} (hsingle : sheet w.1 (!b) = {r}) (f : Bool) (u : F) :
    (∑ i : F, v (place (!b) i)*q^((place (!b) i).val*(place f u).val)) =
      scalar q b f r u * single v b f r := by
  rw [Finset.sum_eq_single r]
  · rw [entry hq,sign_flip,scalar,single]
    ring
  · intro i _ ne
    rw [singleton_off hv hsingle i ne,zero_mul]
  · intro h
    exact (h (Finset.mem_univ r)).elim

theorem projected (hq : IsPrimitiveRoot q 22) (hv : Left22 q w v)
    {b : Bool} {r : F} (hsingle : sheet w.1 (!b) = {r})
    (d c : F) (f : Bool) (j : F) (hj : j ∈ pull d c (sheet w.2 f)) :
    forward (root q d) (amplitude q v b r c) j + single v b f r = 0 := by
  have k := (sheet_mem w.2 f _).mp ((in_pull d c _ j).mp hj)
  have eq := hv.van _ k
  rw [split_sum b,major_sum hq v b f r d c j,
    minor_sum hq hv hsingle f (line d c j),← mul_add] at eq
  have live : scalar q b f r (line d c j) ≠ 0 :=
    mul_ne_zero (sign_live b f) (wave_live (negative11 hq) _)
  exact (mul_eq_zero.mp eq).resolve_left live

theorem signed (hq : IsPrimitiveRoot q 22) (hv : Left22 q w v)
    {b : Bool} {r : F} (hsingle : sheet w.1 (!b) = {r}) (d c : F) (e : Bool) :
    Left (root q d) (pull d c (sheet w.2 e)) (pull d c (sheet w.2 (!e)))
      (amplitude q v b r c) (single v b e r) := by
  refine ⟨projected hq hv hsingle d c e,fun j hj => ?_⟩
  have h := projected hq hv hsingle d c (!e) j hj
  rw [single,twin_sign,neg_mul,← sub_eq_add_neg] at h
  exact h

theorem restore_zero (hq : IsPrimitiveRoot q 22) (hv : Left22 q w v)
    {b e : Bool} {r c : F} (hsingle : sheet w.1 (!b) = {r})
    (short : single v b e r=0) (long : ∀ t, amplitude q v b r c t=0) :
    ∀ i, v i=0 := by
  have atR : v (place (!b) r) = 0 :=
    (mul_eq_zero.mp short).resolve_left (sign_live true e)
  intro i
  rcases bit_split b i with p|p
  · have h := (mul_eq_zero.mp (long (residue i-r))).resolve_right
      (wave_live (negative11 hq) _)
    rw [sub_add_cancel,place_at i b p] at h
    exact h
  · by_cases h : residue i = r
    · have t := place_at i (!b) p
      rw [h] at t
      rw [← t]
      exact atR
    · have t := singleton_off hv hsingle (residue i) h
      rw [place_at i (!b) p] at t
      exact t

end Cyc22.Eleven.Fixture.Transport.Cover.Moment
end
