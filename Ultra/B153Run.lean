module

public import Ultra.B153Keys

@[expose] public section
namespace Ultra.Sieve
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass153 : run plan153 (total plan153 keys153) keys153 (fun _ => 0) = true := by decide +kernel
end Ultra.Sieve
