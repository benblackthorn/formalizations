module

public import Cyc22EraseLiveBillRoles
public import Cyc22L198Reading

public section

/- The two cyclic lengths and the boundary calculation at order 22. -/
namespace RF.CyclicRootRoles

/-- Both cyclic-root lengths together with the boundary count for order twenty-two. -/
@[expose] def printedCyclicSchemes : Prop := PrintedLengths ∧ At22.printedBoundary

end RF.CyclicRootRoles
