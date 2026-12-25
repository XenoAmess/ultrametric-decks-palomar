module

public import Ultra.B406Keys
public import Ultra.B406Tree

@[expose] public section
namespace Ultra.Sieve
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem align406 : fits keys406 B406 = true := by decide +kernel
end Ultra.Sieve
