module

public import BHP7JointPlusData

public section

namespace Butson.EightGap.Spin.JointPlus

open JointRows

private theorem s500 : schurBlock (tagged 5 0 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s501 : schurBlock (tagged 5 0 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s502 : schurBlock (tagged 5 0 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s503 : schurBlock (tagged 5 0 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line50 : ∀ k, schurBlock (tagged 5 0 k) :=
  cover4 (fun k => schurBlock (tagged 5 0 k)) s500 s501 s502 s503

private theorem s510 : schurBlock (tagged 5 1 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s511 : schurBlock (tagged 5 1 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s512 : schurBlock (tagged 5 1 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s513 : schurBlock (tagged 5 1 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line51 : ∀ k, schurBlock (tagged 5 1 k) :=
  cover4 (fun k => schurBlock (tagged 5 1 k)) s510 s511 s512 s513

private theorem s520 : schurBlock (tagged 5 2 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s521 : schurBlock (tagged 5 2 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s522 : schurBlock (tagged 5 2 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s523 : schurBlock (tagged 5 2 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line52 : ∀ k, schurBlock (tagged 5 2 k) :=
  cover4 (fun k => schurBlock (tagged 5 2 k)) s520 s521 s522 s523

private theorem s530 : schurBlock (tagged 5 3 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s531 : schurBlock (tagged 5 3 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s532 : schurBlock (tagged 5 3 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s533 : schurBlock (tagged 5 3 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line53 : ∀ k, schurBlock (tagged 5 3 k) :=
  cover4 (fun k => schurBlock (tagged 5 3 k)) s530 s531 s532 s533

private theorem s540 : schurBlock (tagged 5 4 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s541 : schurBlock (tagged 5 4 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s542 : schurBlock (tagged 5 4 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s543 : schurBlock (tagged 5 4 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line54 : ∀ k, schurBlock (tagged 5 4 k) :=
  cover4 (fun k => schurBlock (tagged 5 4 k)) s540 s541 s542 s543

private theorem s550 : schurBlock (tagged 5 5 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s551 : schurBlock (tagged 5 5 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s552 : schurBlock (tagged 5 5 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem s553 : schurBlock (tagged 5 5 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem line55 : ∀ k, schurBlock (tagged 5 5 k) :=
  cover4 (fun k => schurBlock (tagged 5 5 k)) s550 s551 s552 s553

theorem plane5 : ∀ j k, schurBlock (tagged 5 j k) :=
  cover6 (fun j => ∀ k, schurBlock (tagged 5 j k))
    line50 line51 line52 line53 line54 line55

end Butson.EightGap.Spin.JointPlus
