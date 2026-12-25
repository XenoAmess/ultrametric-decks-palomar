module

public import Ultra.B153Keys
public import Ultra.B153Tree

@[expose] public section
namespace Ultra.Sieve
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem align153 : fits keys153 B153 = true := by decide +kernel
end Ultra.Sieve
