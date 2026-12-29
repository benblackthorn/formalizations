module

public import Cyc22DigitsLabelCentralFlatJetDuoEcho

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {u v h k : F} {N : Keys} {q : C22ProjectiveRoot}
  {y t : Labels} {A B : Signal}

theorem fork_dot (x y z w : Vec Bits) :
    act (axle x y) (axle z w) = act x z * act y w - act x w * act y z := by
  simp [act,axle]
  ring

theorem dot_echo (y : Labels) (u h : F) :
    act (bitRay y u) (bitRay (-y) h) = echo y (u-h) := by
  have he (r : F) : u*r+h*(-r) = (u-h)*r := by ring
  simp only [act,bitRay,Pi.neg_apply,← pulse_add,he,echo,total]

theorem gate_ident (hy : Clean y) (C : Vec Bits) :
    (fun i => gateBits y C (y i)) = C := by
  funext i
  fin_cases i <;> simp [gateBits,hy.1,hy.2.1,hy.2.2,
    Ne.symm hy.1,Ne.symm hy.2.1,Ne.symm hy.2.2]

theorem equal_echo (hy : Clean y) (he : signedDuo N y y u v h k = 0) :
    echo y (u-h)*echo y (v-k) = echo y (u-k)*echo y (v-h) := by
  have hh := meet_zero he
  rw [gate_ident hy,forkAt,forkAt,fork_dot,dot_echo,dot_echo,dot_echo,dot_echo] at hh
  exact sub_eq_zero.mp hh

theorem halo_pair (y : Labels) (x z : F) :
    halo y x * halo y z = (echo y x * echo y z) * (echo y x * echo y z)^32 := by
  rw [mul_pow,echo_reverse,echo_reverse,halo,halo]
  ring

/-- A putative identical triple gives the same binary
stamp sum for two opposing matchings. Both matchings use
the original doubles u,v and the original holes h,k. -/
theorem no_concentric (m : Duo u v h k N) (e : Bool) :
    signedDuo N (frame e) (frame e) u v h k ≠ 0 := by
  intro he
  have hh : halo (frame e) (u-h)*halo (frame e) (v-k) =
      halo (frame e) (u-k)*halo (frame e) (v-h) := by
    rw [halo_pair,halo_pair,equal_echo (frame_clean e) he]
  rw [halo_read _ (sub_ne_zero.mpr m.uh),halo_read _ (sub_ne_zero.mpr m.vk),
    halo_read _ (sub_ne_zero.mpr m.uk),halo_read _ (sub_ne_zero.mpr m.vh),
    ← pow_add,← pow_add] at hh
  exact split_stamps m (cycle_unique (halo_period _ _) (frame_cycle e)
    (stamp_limit _ _) (stamp_limit _ _) hh)

theorem change_same (N : Keys) : changeKeys 0 1 N = N := by
  have he : changeKey 0 1 = id := by funext x; simp [changeKey]
  rw [changeKeys,he,Finset.image_id]

theorem duo_unequal (hy : Clean y) (m : Duo u v h k N)
    (w : DuoAt q y t u v h k N A B) : Sites y ≠ Sites t := by
  intro he
  obtain ⟨_,⟨e,p,hp,rfl⟩,hr⟩ := frame_exists (trays_mem.mpr (three_keys hy))
  have hb := tilt_ne (routing hp)
  have hw : DuoAt q (routed e p) (routed e p) u v h k N A B := by
    rw [DuoAt,hr]
    rw [DuoAt,← he] at w
    exact w
  have hc : Clean (routed e p) := move_clean _ hb (frame_clean e)
  apply no_concentric m e
  apply (duo_move_iff 0 one_ne_zero p.1 hb N (frame e) (frame e) u v h k).mp
  have ha : changeKey 0 1 = id := by funext x; simp [changeKey]
  rw [change_same,ha]
  exact integral_duo hc hc m hw

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
