module

public import BHP12DecoderCertify

public section

/- Independent scalar gates, at most 25 field identities per proof.
   No table is treated as a hypothesis. -/
noncomputable section

namespace Butson.DirectionLaw.Optimizer.Decoder

private theorem row_aaa : Good .a .a .a :=
  certify .a .a .a none 1 0 1 2 (by decide) (by decide) (by decide)

private theorem row_aab : Good .a .a .b :=
  certify .a .a .b (some .aabab) 1 3 1 0 (by decide) (by decide) (by decide)

private theorem row_aba : Good .a .b .a :=
  certify .a .b .a (some .aabab) 1 1 1 0 (by decide) (by decide) (by decide)

private theorem row_abb : Good .a .b .b :=
  certify .a .b .b (some .aabab) 1 2 1 0 (by decide) (by decide) (by decide)

private theorem row_baa : Good .b .a .a :=
  certify .b .a .a (some .aabab) 2 0 1 0 (by decide) (by decide) (by decide)

private theorem row_bab : Good .b .a .b :=
  certify .b .a .b (some .aabab) 1 4 1 0 (by decide) (by decide) (by decide)

private theorem row_bba : Good .b .b .a :=
  certify .b .b .a (some .aabab) 2 4 1 0 (by decide) (by decide) (by decide)

private theorem row_bbb : Good .b .b .b :=
  certify .b .b .b none 1 1 1 2 (by decide) (by decide) (by decide)

private theorem row_aac : Good .a .a .c :=
  certify .a .a .c (some .aaabc) 2 1 1 0 (by decide) (by decide) (by decide)

private theorem row_abc : Good .a .b .c :=
  certify .a .b .c (some .abbcc) 2 2 3 1 (by decide) (by decide) (by decide)

private theorem row_bac : Good .b .a .c :=
  certify .b .a .c (some .abccb) 1 1 3 1 (by decide) (by decide) (by decide)

private theorem row_bbc : Good .b .b .c :=
  certify .b .b .c (some .aaabc) 1 4 3 2 (by decide) (by decide) (by decide)

private theorem row_aca : Good .a .c .a :=
  certify .a .c .a (some .aaabc) 2 2 4 1 (by decide) (by decide) (by decide)

private theorem row_acb : Good .a .c .b :=
  certify .a .c .b (some .abbcc) 2 4 2 0 (by decide) (by decide) (by decide)

private theorem row_acc : Good .a .c .c :=
  certify .a .c .c (some .abccb) 1 4 2 4 (by decide) (by decide) (by decide)

private theorem row_acd : Good .a .c .d :=
  certify .a .c .d (some .bacfa) 4 1 3 3 (by decide) (by decide) (by decide)

private theorem row_ace : Good .a .c .e :=
  certify .a .c .e (some .bacea) 1 4 1 0 (by decide) (by decide) (by decide)

private theorem row_acf : Good .a .c .f :=
  certify .a .c .f (some .bacfa) 1 4 1 0 (by decide) (by decide) (by decide)

private theorem row_bca : Good .b .c .a :=
  certify .b .c .a (some .abbcc) 1 2 3 1 (by decide) (by decide) (by decide)

private theorem row_bcb : Good .b .c .b :=
  certify .b .c .b (some .aaabc) 2 3 2 4 (by decide) (by decide) (by decide)

private theorem row_bcc : Good .b .c .c :=
  certify .b .c .c (some .abbcc) 1 0 1 0 (by decide) (by decide) (by decide)

private theorem row_bcd : Good .b .c .d :=
  certify .b .c .d (some .bacea) 2 2 4 1 (by decide) (by decide) (by decide)

private theorem row_bce : Good .b .c .e :=
  certify .b .c .e (some .bacfa) 3 3 1 2 (by decide) (by decide) (by decide)

private theorem row_bcf : Good .b .c .f :=
  certify .b .c .f (some .bacfa) 2 2 1 4 (by decide) (by decide) (by decide)

private theorem row_caa : Good .c .a .a :=
  certify .c .a .a (some .aaabc) 1 2 1 0 (by decide) (by decide) (by decide)

private theorem row_cab : Good .c .a .b :=
  certify .c .a .b (some .abbcc) 2 1 3 1 (by decide) (by decide) (by decide)

private theorem row_cac : Good .c .a .c :=
  certify .c .a .c (some .abbcc) 2 3 3 2 (by decide) (by decide) (by decide)

private theorem row_cad : Good .c .a .d :=
  certify .c .a .d (some .bacfa) 1 1 2 3 (by decide) (by decide) (by decide)

private theorem row_cae : Good .c .a .e :=
  certify .c .a .e (some .bacfa) 4 4 3 0 (by decide) (by decide) (by decide)

private theorem row_caf : Good .c .a .f :=
  certify .c .a .f (some .bacea) 1 1 3 2 (by decide) (by decide) (by decide)

private theorem row_cba : Good .c .b .a :=
  certify .c .b .a (some .abccb) 1 3 2 0 (by decide) (by decide) (by decide)

private theorem row_cbb : Good .c .b .b :=
  certify .c .b .b (some .aaabc) 2 4 3 2 (by decide) (by decide) (by decide)

private theorem row_cbc : Good .c .b .c :=
  certify .c .b .c (some .abbcc) 2 0 1 0 (by decide) (by decide) (by decide)

private theorem row_cbd : Good .c .b .d :=
  certify .c .b .d (some .bacfa) 4 2 3 2 (by decide) (by decide) (by decide)

private theorem row_cbe : Good .c .b .e :=
  certify .c .b .e (some .bacfa) 1 3 4 4 (by decide) (by decide) (by decide)

private theorem row_cbf : Good .c .b .f :=
  certify .c .b .f (some .bacea) 1 3 1 3 (by decide) (by decide) (by decide)

private theorem row_cca : Good .c .c .a :=
  certify .c .c .a (some .abbcc) 1 4 3 2 (by decide) (by decide) (by decide)

private theorem row_ccb : Good .c .c .b :=
  certify .c .c .b (some .abccb) 1 0 1 0 (by decide) (by decide) (by decide)

private theorem row_ccc : Good .c .c .c :=
  certify .c .c .c (some .aaabc) 1 3 3 1 (by decide) (by decide) (by decide)

private theorem row_ccd : Good .c .c .d :=
  certify .c .c .d (some .bacea) 2 0 3 1 (by decide) (by decide) (by decide)

private theorem row_cce : Good .c .c .e :=
  certify .c .c .e (some .bacfa) 2 0 3 1 (by decide) (by decide) (by decide)

private theorem row_ccf : Good .c .c .f :=
  certify .c .c .f (some .bacfa) 3 0 1 1 (by decide) (by decide) (by decide)

private theorem row_cda : Good .c .d .a :=
  certify .c .d .a (some .bacea) 2 1 1 1 (by decide) (by decide) (by decide)

private theorem row_cdb : Good .c .d .b :=
  certify .c .d .b (some .bacfa) 1 0 2 4 (by decide) (by decide) (by decide)

private theorem row_cdc : Good .c .d .c :=
  certify .c .d .c (some .bacfa) 4 3 4 3 (by decide) (by decide) (by decide)

private theorem row_cdd : Good .c .d .d :=
  certify .c .d .d (some .bacea) 2 3 2 1 (by decide) (by decide) (by decide)

private theorem row_cde : Good .c .d .e :=
  certify .c .d .e (some .bcdef) 1 3 2 3 (by decide) (by decide) (by decide)

private theorem row_cdf : Good .c .d .f :=
  certify .c .d .f (some .bcdef) 1 1 2 1 (by decide) (by decide) (by decide)

private theorem row_cea : Good .c .e .a :=
  certify .c .e .a (some .bacfa) 2 1 2 1 (by decide) (by decide) (by decide)

private theorem row_ceb : Good .c .e .b :=
  certify .c .e .b (some .bacea) 1 0 2 4 (by decide) (by decide) (by decide)

private theorem row_cec : Good .c .e .c :=
  certify .c .e .c (some .bacea) 1 2 1 0 (by decide) (by decide) (by decide)

private theorem row_ced : Good .c .e .d :=
  certify .c .e .d (some .bcdef) 1 4 2 2 (by decide) (by decide) (by decide)

private theorem row_cee : Good .c .e .e :=
  certify .c .e .e (some .bacfa) 3 2 3 4 (by decide) (by decide) (by decide)

private theorem row_cef : Good .c .e .f :=
  certify .c .e .f (some .bcdef) 1 0 4 0 (by decide) (by decide) (by decide)

private theorem row_cfa : Good .c .f .a :=
  certify .c .f .a (some .bacfa) 3 4 4 1 (by decide) (by decide) (by decide)

private theorem row_cfb : Good .c .f .b :=
  certify .c .f .b (some .bacfa) 4 0 4 2 (by decide) (by decide) (by decide)

private theorem row_cfc : Good .c .f .c :=
  certify .c .f .c (some .bacfa) 1 2 4 0 (by decide) (by decide) (by decide)

private theorem row_cfd : Good .c .f .d :=
  certify .c .f .d (some .bcdef) 1 2 3 1 (by decide) (by decide) (by decide)

private theorem row_cfe : Good .c .f .e :=
  certify .c .f .e (some .bcdfe) 1 0 4 0 (by decide) (by decide) (by decide)

private theorem row_cff : Good .c .f .f :=
  certify .c .f .f (some .bacfa) 2 3 2 2 (by decide) (by decide) (by decide)

private theorem flat : ∀ a b c : Bool, Good (low a) (low b) (low c)
  | false, false, false => row_aaa
  | false, false, true => row_aab
  | false, true, false => row_aba
  | false, true, true => row_abb
  | true, false, false => row_baa
  | true, false, true => row_bab
  | true, true, false => row_bba
  | true, true, true => row_bbb

private theorem third : ∀ a b : Bool, Good (low a) (low b) .c
  | false, false => row_aac
  | false, true => row_abc
  | true, false => row_bac
  | true, true => row_bbc

private theorem second : ∀ (a : Bool) (z : Hue), Good (low a) .c z
  | false, .a => row_aca
  | false, .b => row_acb
  | false, .c => row_acc
  | false, .d => row_acd
  | false, .e => row_ace
  | false, .f => row_acf
  | true, .a => row_bca
  | true, .b => row_bcb
  | true, .c => row_bcc
  | true, .d => row_bcd
  | true, .e => row_bce
  | true, .f => row_bcf

private theorem headC : ∀ y z : Hue, Good .c y z
  | .a, .a => row_caa
  | .a, .b => row_cab
  | .a, .c => row_cac
  | .a, .d => row_cad
  | .a, .e => row_cae
  | .a, .f => row_caf
  | .b, .a => row_cba
  | .b, .b => row_cbb
  | .b, .c => row_cbc
  | .b, .d => row_cbd
  | .b, .e => row_cbe
  | .b, .f => row_cbf
  | .c, .a => row_cca
  | .c, .b => row_ccb
  | .c, .c => row_ccc
  | .c, .d => row_ccd
  | .c, .e => row_cce
  | .c, .f => row_ccf
  | .d, .a => row_cda
  | .d, .b => row_cdb
  | .d, .c => row_cdc
  | .d, .d => row_cdd
  | .d, .e => row_cde
  | .d, .f => row_cdf
  | .e, .a => row_cea
  | .e, .b => row_ceb
  | .e, .c => row_cec
  | .e, .d => row_ced
  | .e, .e => row_cee
  | .e, .f => row_cef
  | .f, .a => row_cfa
  | .f, .b => row_cfb
  | .f, .c => row_cfc
  | .f, .d => row_cfd
  | .f, .e => row_cfe
  | .f, .f => row_cff

theorem sixty : Sixty := ⟨flat,third,second,headC⟩

theorem decoded (π : Family 5) : Decoded π := via_sixty sixty π

theorem comparison (π : Family 5) :
    0 < cyclic π ∧ cyclic π ≤ joint π ∧
    scaled (cyclic π) (joint π) ≤ bound (cyclic π) (joint π) ∧
    (scaled (cyclic π) (joint π) = bound (cyclic π) (joint π) ↔
      Related Butson.ShiftChart.BaseComparison.exceptional π) :=
  optimal π (decoded π)

end Butson.DirectionLaw.Optimizer.Decoder
