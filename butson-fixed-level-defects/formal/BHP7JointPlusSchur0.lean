module

public import BHP7JointPlusData

public section

namespace Butson.EightGap.Spin.JointPlus

open JointRows

private theorem s000 : schurBlock (tagged 0 0 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s001 : schurBlock (tagged 0 0 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s002 : schurBlock (tagged 0 0 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s003 : schurBlock (tagged 0 0 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line00 : ∀ k, schurBlock (tagged 0 0 k) :=
  cover4 (fun k => schurBlock (tagged 0 0 k)) s000 s001 s002 s003

private theorem s010 : schurBlock (tagged 0 1 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s011 : schurBlock (tagged 0 1 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s012 : schurBlock (tagged 0 1 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s013 : schurBlock (tagged 0 1 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line01 : ∀ k, schurBlock (tagged 0 1 k) :=
  cover4 (fun k => schurBlock (tagged 0 1 k)) s010 s011 s012 s013

private theorem s020 : schurBlock (tagged 0 2 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s021 : schurBlock (tagged 0 2 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s022 : schurBlock (tagged 0 2 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s023 : schurBlock (tagged 0 2 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line02 : ∀ k, schurBlock (tagged 0 2 k) :=
  cover4 (fun k => schurBlock (tagged 0 2 k)) s020 s021 s022 s023

private theorem s030 : schurBlock (tagged 0 3 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s031 : schurBlock (tagged 0 3 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s032 : schurBlock (tagged 0 3 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s033 : schurBlock (tagged 0 3 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line03 : ∀ k, schurBlock (tagged 0 3 k) :=
  cover4 (fun k => schurBlock (tagged 0 3 k)) s030 s031 s032 s033

private theorem s040 : schurBlock (tagged 0 4 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s041 : schurBlock (tagged 0 4 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s042 : schurBlock (tagged 0 4 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s043 : schurBlock (tagged 0 4 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line04 : ∀ k, schurBlock (tagged 0 4 k) :=
  cover4 (fun k => schurBlock (tagged 0 4 k)) s040 s041 s042 s043

private theorem s050 : schurBlock (tagged 0 5 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s051 : schurBlock (tagged 0 5 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s052 : schurBlock (tagged 0 5 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s053 : schurBlock (tagged 0 5 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line05 : ∀ k, schurBlock (tagged 0 5 k) :=
  cover4 (fun k => schurBlock (tagged 0 5 k)) s050 s051 s052 s053

theorem plane0 : ∀ j k, schurBlock (tagged 0 j k) :=
  cover6 (fun j => ∀ k, schurBlock (tagged 0 j k))
    line00 line01 line02 line03 line04 line05

end Butson.EightGap.Spin.JointPlus
