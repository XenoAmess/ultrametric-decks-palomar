module

public import Ultra.B485Passbb

@[expose] public section
namespace Ultra.Sieve
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass485 : run plan485 (total plan485 keys485) keys485 (fun _ => 0) = true :=
  both (both subaa subab) (both subba subbb)
end Ultra.Sieve
