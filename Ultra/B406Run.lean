module

public import Ultra.B406Keys
public import Ultra.B153
public import Ultra.Table511
public import Ultra.Table512
public import Ultra.Table510

@[expose] public section
namespace Ultra.Sieve
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass406 : run plan406 (total plan406 keys406) keys406 (fun _ => 0) = true := by decide +kernel
end Ultra.Sieve
