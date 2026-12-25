module

public import Ultra.B406Tree

@[expose] public section
namespace Ultra.Sieve
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem segB406_3 : seg 406 B406 9 12 := segment (by decide +kernel)
theorem segB406_7 : seg 406 B406 21 24 := segment (by decide +kernel)
theorem segB406_11 : seg 406 B406 33 36 := segment (by decide +kernel)
theorem segB406_15 : seg 406 B406 45 48 := segment (by decide +kernel)
theorem segB406_19 : seg 406 B406 57 60 := segment (by decide +kernel)
theorem segB406_23 : seg 406 B406 69 72 := segment (by decide +kernel)
theorem segB406_27 : seg 406 B406 81 84 := segment (by decide +kernel)
theorem segB406_31 : seg 406 B406 93 96 := segment (by decide +kernel)
theorem segB406_35 : seg 406 B406 105 108 := segment (by decide +kernel)
theorem segB406_39 : seg 406 B406 117 120 := segment (by decide +kernel)
theorem segB406_43 : seg 406 B406 129 132 := segment (by decide +kernel)
end Ultra.Sieve
