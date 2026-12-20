module

public import TerminalFrequency
public import TerminalWords

public section

namespace Census.Terminal

theorem rows001to025_checked :
    rows001to025.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows026to050_checked :
    rows026to050.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows051to075_checked :
    rows051to075.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows076to100_checked :
    rows076to100.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows101to125_checked :
    rows101to125.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows126to150_checked :
    rows126to150.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows151to175_checked :
    rows151to175.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

theorem rows176to200_checked :
    rows176to200.all (fun q => checkPair q.1 q.2) = true := by
  decide +kernel

end Census.Terminal
