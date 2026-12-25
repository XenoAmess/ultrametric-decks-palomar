module

public import Ultra.B406Tree

@[expose] public section
namespace Ultra.Sieve
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem segB406_1 : seg 406 B406 3 6 := segment (by decide +kernel)
theorem segB406_5 : seg 406 B406 15 18 := segment (by decide +kernel)
theorem segB406_9 : seg 406 B406 27 30 := segment (by decide +kernel)
theorem segB406_13 : seg 406 B406 39 42 := segment (by decide +kernel)
theorem segB406_17 : seg 406 B406 51 54 := segment (by decide +kernel)
theorem segB406_21 : seg 406 B406 63 66 := segment (by decide +kernel)
theorem segB406_25 : seg 406 B406 75 78 := segment (by decide +kernel)
theorem segB406_29 : seg 406 B406 87 90 := segment (by decide +kernel)
theorem segB406_33 : seg 406 B406 99 102 := segment (by decide +kernel)
theorem segB406_37 : seg 406 B406 111 114 := segment (by decide +kernel)
theorem segB406_41 : seg 406 B406 123 126 := segment (by decide +kernel)
theorem segB406_45 : seg 406 B406 135 136 := segment (by decide +kernel)
end Ultra.Sieve
