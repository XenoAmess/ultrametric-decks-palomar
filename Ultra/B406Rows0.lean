module

public import Ultra.B406Tree

@[expose] public section
namespace Ultra.Sieve
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem segB406_0 : seg 406 B406 0 3 := segment (by decide +kernel)
theorem segB406_4 : seg 406 B406 12 15 := segment (by decide +kernel)
theorem segB406_8 : seg 406 B406 24 27 := segment (by decide +kernel)
theorem segB406_12 : seg 406 B406 36 39 := segment (by decide +kernel)
theorem segB406_16 : seg 406 B406 48 51 := segment (by decide +kernel)
theorem segB406_20 : seg 406 B406 60 63 := segment (by decide +kernel)
theorem segB406_24 : seg 406 B406 72 75 := segment (by decide +kernel)
theorem segB406_28 : seg 406 B406 84 87 := segment (by decide +kernel)
theorem segB406_32 : seg 406 B406 96 99 := segment (by decide +kernel)
theorem segB406_36 : seg 406 B406 108 111 := segment (by decide +kernel)
theorem segB406_40 : seg 406 B406 120 123 := segment (by decide +kernel)
theorem segB406_44 : seg 406 B406 132 135 := segment (by decide +kernel)
end Ultra.Sieve
