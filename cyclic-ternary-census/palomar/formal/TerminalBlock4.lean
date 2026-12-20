module

public import TerminalFrequency
public import TerminalWords

public section

namespace Census.Terminal

theorem rows601to625_checked :
    rows601to625.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows626to650_checked :
    rows626to650.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows651to675_checked :
    rows651to675.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows676to700_checked :
    rows676to700.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows701to725_checked :
    rows701to725.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows726to750_checked :
    rows726to750.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows751to775_checked :
    rows751to775.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows776to794_checked :
    rows776to794.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

end Census.Terminal
