module

public import TerminalFrequency
public import TerminalWords

public section

namespace Census.Terminal

theorem rows201to225_checked :
    rows201to225.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows226to250_checked :
    rows226to250.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows251to275_checked :
    rows251to275.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows276to300_checked :
    rows276to300.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows301to325_checked :
    rows301to325.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows326to350_checked :
    rows326to350.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows351to375_checked :
    rows351to375.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows376to400_checked :
    rows376to400.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

end Census.Terminal
