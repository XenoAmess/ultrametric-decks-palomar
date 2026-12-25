module

public import Ultra.B485Tree

@[expose] public section
namespace Ultra.Sieve
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem segB485_3 : seg 485 B485 9 12 := segment (by decide +kernel)
theorem segB485_7 : seg 485 B485 21 24 := segment (by decide +kernel)
theorem segB485_11 : seg 485 B485 33 36 := segment (by decide +kernel)
theorem segB485_15 : seg 485 B485 45 48 := segment (by decide +kernel)
theorem segB485_19 : seg 485 B485 57 60 := segment (by decide +kernel)
theorem segB485_23 : seg 485 B485 69 72 := segment (by decide +kernel)
theorem segB485_27 : seg 485 B485 81 84 := segment (by decide +kernel)
theorem segB485_31 : seg 485 B485 93 96 := segment (by decide +kernel)
theorem segB485_35 : seg 485 B485 105 108 := segment (by decide +kernel)
theorem segB485_39 : seg 485 B485 117 120 := segment (by decide +kernel)
theorem segB485_43 : seg 485 B485 129 132 := segment (by decide +kernel)
theorem segB485_47 : seg 485 B485 141 144 := segment (by decide +kernel)
theorem segB485_51 : seg 485 B485 153 156 := segment (by decide +kernel)
end Ultra.Sieve
