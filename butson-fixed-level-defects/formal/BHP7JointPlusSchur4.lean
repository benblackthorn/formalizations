module

public import BHP7JointPlusData

public section

namespace Butson.EightGap.Spin.JointPlus

open JointRows

private theorem s400 : schurBlock (tagged 4 0 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s401 : schurBlock (tagged 4 0 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s402 : schurBlock (tagged 4 0 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s403 : schurBlock (tagged 4 0 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line40 : ∀ k, schurBlock (tagged 4 0 k) :=
  cover4 (fun k => schurBlock (tagged 4 0 k)) s400 s401 s402 s403

private theorem s410 : schurBlock (tagged 4 1 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s411 : schurBlock (tagged 4 1 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s412 : schurBlock (tagged 4 1 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s413 : schurBlock (tagged 4 1 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line41 : ∀ k, schurBlock (tagged 4 1 k) :=
  cover4 (fun k => schurBlock (tagged 4 1 k)) s410 s411 s412 s413

private theorem s420 : schurBlock (tagged 4 2 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s421 : schurBlock (tagged 4 2 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s422 : schurBlock (tagged 4 2 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s423 : schurBlock (tagged 4 2 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line42 : ∀ k, schurBlock (tagged 4 2 k) :=
  cover4 (fun k => schurBlock (tagged 4 2 k)) s420 s421 s422 s423

private theorem s430 : schurBlock (tagged 4 3 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s431 : schurBlock (tagged 4 3 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s432 : schurBlock (tagged 4 3 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s433 : schurBlock (tagged 4 3 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line43 : ∀ k, schurBlock (tagged 4 3 k) :=
  cover4 (fun k => schurBlock (tagged 4 3 k)) s430 s431 s432 s433

private theorem s440 : schurBlock (tagged 4 4 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s441 : schurBlock (tagged 4 4 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s442 : schurBlock (tagged 4 4 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s443 : schurBlock (tagged 4 4 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line44 : ∀ k, schurBlock (tagged 4 4 k) :=
  cover4 (fun k => schurBlock (tagged 4 4 k)) s440 s441 s442 s443

private theorem s450 : schurBlock (tagged 4 5 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s451 : schurBlock (tagged 4 5 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s452 : schurBlock (tagged 4 5 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s453 : schurBlock (tagged 4 5 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line45 : ∀ k, schurBlock (tagged 4 5 k) :=
  cover4 (fun k => schurBlock (tagged 4 5 k)) s450 s451 s452 s453

theorem plane4 : ∀ j k, schurBlock (tagged 4 j k) :=
  cover6 (fun j => ∀ k, schurBlock (tagged 4 j k))
    line40 line41 line42 line43 line44 line45

end Butson.EightGap.Spin.JointPlus
