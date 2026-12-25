module

public import Ultra.B485Passaa

@[expose] public section
namespace Ultra.Sieve
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem subab : planOK g0ab f0ab := by unfold planOK; decide +kernel
end Ultra.Sieve
