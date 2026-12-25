module

public import Ultra.B485Keys
public import Ultra.B485Tree

@[expose] public section
namespace Ultra.Sieve
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem align485 : fits keys485 B485 = true := by decide +kernel
end Ultra.Sieve
