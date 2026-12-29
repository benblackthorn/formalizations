module

public import BHP7JointPlusData

public section

namespace Butson.EightGap.Spin.JointPlus

open JointRows

private theorem s300 : schurBlock (tagged 3 0 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s301 : schurBlock (tagged 3 0 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s302 : schurBlock (tagged 3 0 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s303 : schurBlock (tagged 3 0 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line30 : ∀ k, schurBlock (tagged 3 0 k) :=
  cover4 (fun k => schurBlock (tagged 3 0 k)) s300 s301 s302 s303

private theorem s310 : schurBlock (tagged 3 1 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s311 : schurBlock (tagged 3 1 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s312 : schurBlock (tagged 3 1 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s313 : schurBlock (tagged 3 1 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line31 : ∀ k, schurBlock (tagged 3 1 k) :=
  cover4 (fun k => schurBlock (tagged 3 1 k)) s310 s311 s312 s313

private theorem s320 : schurBlock (tagged 3 2 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s321 : schurBlock (tagged 3 2 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s322 : schurBlock (tagged 3 2 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s323 : schurBlock (tagged 3 2 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line32 : ∀ k, schurBlock (tagged 3 2 k) :=
  cover4 (fun k => schurBlock (tagged 3 2 k)) s320 s321 s322 s323

private theorem s330 : schurBlock (tagged 3 3 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s331 : schurBlock (tagged 3 3 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s332 : schurBlock (tagged 3 3 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s333 : schurBlock (tagged 3 3 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line33 : ∀ k, schurBlock (tagged 3 3 k) :=
  cover4 (fun k => schurBlock (tagged 3 3 k)) s330 s331 s332 s333

private theorem s340 : schurBlock (tagged 3 4 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s341 : schurBlock (tagged 3 4 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s342 : schurBlock (tagged 3 4 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s343 : schurBlock (tagged 3 4 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line34 : ∀ k, schurBlock (tagged 3 4 k) :=
  cover4 (fun k => schurBlock (tagged 3 4 k)) s340 s341 s342 s343

private theorem s350 : schurBlock (tagged 3 5 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s351 : schurBlock (tagged 3 5 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s352 : schurBlock (tagged 3 5 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s353 : schurBlock (tagged 3 5 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line35 : ∀ k, schurBlock (tagged 3 5 k) :=
  cover4 (fun k => schurBlock (tagged 3 5 k)) s350 s351 s352 s353

theorem plane3 : ∀ j k, schurBlock (tagged 3 j k) :=
  cover6 (fun j => ∀ k, schurBlock (tagged 3 j k))
    line30 line31 line32 line33 line34 line35

end Butson.EightGap.Spin.JointPlus
