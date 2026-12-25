module

public import Ultra.B406Tree

@[expose] public section
namespace Ultra.Sieve
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem segB406_2 : seg 406 B406 6 9 := segment (by decide +kernel)
theorem segB406_6 : seg 406 B406 18 21 := segment (by decide +kernel)
theorem segB406_10 : seg 406 B406 30 33 := segment (by decide +kernel)
theorem segB406_14 : seg 406 B406 42 45 := segment (by decide +kernel)
theorem segB406_18 : seg 406 B406 54 57 := segment (by decide +kernel)
theorem segB406_22 : seg 406 B406 66 69 := segment (by decide +kernel)
theorem segB406_26 : seg 406 B406 78 81 := segment (by decide +kernel)
theorem segB406_30 : seg 406 B406 90 93 := segment (by decide +kernel)
theorem segB406_34 : seg 406 B406 102 105 := segment (by decide +kernel)
theorem segB406_38 : seg 406 B406 114 117 := segment (by decide +kernel)
theorem segB406_42 : seg 406 B406 126 129 := segment (by decide +kernel)
end Ultra.Sieve
