module

public import TerminalBlock1
public import TerminalBlock2
public import TerminalBlock3
public import TerminalBlock4

public section

namespace Census.Terminal

theorem catalogue_checked : catalogue.all (fun q => checkPair q.1 q.2) = true := by
  simp only [catalogue, List.all_append,
    rows001to025_checked, rows026to050_checked, rows051to075_checked, rows076to100_checked,
    rows101to125_checked, rows126to150_checked, rows151to175_checked, rows176to200_checked,
    rows201to225_checked, rows226to250_checked, rows251to275_checked, rows276to300_checked,
    rows301to325_checked, rows326to350_checked, rows351to375_checked, rows376to400_checked,
    rows401to425_checked, rows426to450_checked, rows451to475_checked, rows476to500_checked,
    rows501to525_checked, rows526to550_checked, rows551to575_checked, rows576to600_checked,
    rows601to625_checked, rows626to650_checked, rows651to675_checked, rows676to700_checked,
    rows701to725_checked, rows726to750_checked, rows751to775_checked, rows776to794_checked,
    Bool.and_self]

theorem distinctPairs : catalogue.Nodup := by decide +kernel

end Census.Terminal
