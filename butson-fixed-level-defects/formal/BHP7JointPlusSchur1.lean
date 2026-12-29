module

public import BHP7JointPlusData

public section

namespace Butson.EightGap.Spin.JointPlus

open JointRows

private theorem s100 : schurBlock (tagged 1 0 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s101 : schurBlock (tagged 1 0 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s102 : schurBlock (tagged 1 0 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s103 : schurBlock (tagged 1 0 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line10 : ∀ k, schurBlock (tagged 1 0 k) :=
  cover4 (fun k => schurBlock (tagged 1 0 k)) s100 s101 s102 s103

private theorem s110 : schurBlock (tagged 1 1 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s111 : schurBlock (tagged 1 1 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s112 : schurBlock (tagged 1 1 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s113 : schurBlock (tagged 1 1 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line11 : ∀ k, schurBlock (tagged 1 1 k) :=
  cover4 (fun k => schurBlock (tagged 1 1 k)) s110 s111 s112 s113

private theorem s120 : schurBlock (tagged 1 2 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s121 : schurBlock (tagged 1 2 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s122 : schurBlock (tagged 1 2 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s123 : schurBlock (tagged 1 2 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line12 : ∀ k, schurBlock (tagged 1 2 k) :=
  cover4 (fun k => schurBlock (tagged 1 2 k)) s120 s121 s122 s123

private theorem s130 : schurBlock (tagged 1 3 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s131 : schurBlock (tagged 1 3 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s132 : schurBlock (tagged 1 3 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s133 : schurBlock (tagged 1 3 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line13 : ∀ k, schurBlock (tagged 1 3 k) :=
  cover4 (fun k => schurBlock (tagged 1 3 k)) s130 s131 s132 s133

private theorem s140 : schurBlock (tagged 1 4 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s141 : schurBlock (tagged 1 4 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s142 : schurBlock (tagged 1 4 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s143 : schurBlock (tagged 1 4 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line14 : ∀ k, schurBlock (tagged 1 4 k) :=
  cover4 (fun k => schurBlock (tagged 1 4 k)) s140 s141 s142 s143

private theorem s150 : schurBlock (tagged 1 5 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s151 : schurBlock (tagged 1 5 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s152 : schurBlock (tagged 1 5 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s153 : schurBlock (tagged 1 5 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line15 : ∀ k, schurBlock (tagged 1 5 k) :=
  cover4 (fun k => schurBlock (tagged 1 5 k)) s150 s151 s152 s153

theorem plane1 : ∀ j k, schurBlock (tagged 1 j k) :=
  cover6 (fun j => ∀ k, schurBlock (tagged 1 j k))
    line10 line11 line12 line13 line14 line15

end Butson.EightGap.Spin.JointPlus
