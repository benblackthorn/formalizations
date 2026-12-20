module

public import TerminalFrequency
public import TerminalWords

public section

namespace Census.Terminal

theorem rows401to425_checked :
    rows401to425.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows426to450_checked :
    rows426to450.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows451to475_checked :
    rows451to475.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows476to500_checked :
    rows476to500.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows501to525_checked :
    rows501to525.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows526to550_checked :
    rows526to550.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows551to575_checked :
    rows551to575.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows576to600_checked :
    rows576to600.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

end Census.Terminal
