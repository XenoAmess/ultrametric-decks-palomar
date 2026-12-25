module

public import Ultra.B485Passab

@[expose] public section
namespace Ultra.Sieve
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem subba : planOK g0ba f0ba := by unfold planOK; decide +kernel
end Ultra.Sieve
