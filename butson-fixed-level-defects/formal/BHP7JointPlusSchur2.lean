module

public import BHP7JointPlusData

public section

namespace Butson.EightGap.Spin.JointPlus

open JointRows

private theorem s200 : schurBlock (tagged 2 0 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s201 : schurBlock (tagged 2 0 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s202 : schurBlock (tagged 2 0 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s203 : schurBlock (tagged 2 0 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line20 : ∀ k, schurBlock (tagged 2 0 k) :=
  cover4 (fun k => schurBlock (tagged 2 0 k)) s200 s201 s202 s203

private theorem s210 : schurBlock (tagged 2 1 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s211 : schurBlock (tagged 2 1 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s212 : schurBlock (tagged 2 1 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s213 : schurBlock (tagged 2 1 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line21 : ∀ k, schurBlock (tagged 2 1 k) :=
  cover4 (fun k => schurBlock (tagged 2 1 k)) s210 s211 s212 s213

private theorem s220 : schurBlock (tagged 2 2 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s221 : schurBlock (tagged 2 2 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s222 : schurBlock (tagged 2 2 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s223 : schurBlock (tagged 2 2 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line22 : ∀ k, schurBlock (tagged 2 2 k) :=
  cover4 (fun k => schurBlock (tagged 2 2 k)) s220 s221 s222 s223

private theorem s230 : schurBlock (tagged 2 3 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s231 : schurBlock (tagged 2 3 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s232 : schurBlock (tagged 2 3 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s233 : schurBlock (tagged 2 3 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line23 : ∀ k, schurBlock (tagged 2 3 k) :=
  cover4 (fun k => schurBlock (tagged 2 3 k)) s230 s231 s232 s233

private theorem s240 : schurBlock (tagged 2 4 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s241 : schurBlock (tagged 2 4 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s242 : schurBlock (tagged 2 4 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s243 : schurBlock (tagged 2 4 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line24 : ∀ k, schurBlock (tagged 2 4 k) :=
  cover4 (fun k => schurBlock (tagged 2 4 k)) s240 s241 s242 s243

private theorem s250 : schurBlock (tagged 2 5 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s251 : schurBlock (tagged 2 5 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s252 : schurBlock (tagged 2 5 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s253 : schurBlock (tagged 2 5 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line25 : ∀ k, schurBlock (tagged 2 5 k) :=
  cover4 (fun k => schurBlock (tagged 2 5 k)) s250 s251 s252 s253

theorem plane2 : ∀ j k, schurBlock (tagged 2 j k) :=
  cover6 (fun j => ∀ k, schurBlock (tagged 2 j k))
    line20 line21 line22 line23 line24 line25

end Butson.EightGap.Spin.JointPlus
