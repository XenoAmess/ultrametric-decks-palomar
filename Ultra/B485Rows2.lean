module

public import Ultra.B485Tree

@[expose] public section
namespace Ultra.Sieve
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem segB485_2 : seg 485 B485 6 9 := segment (by decide +kernel)
theorem segB485_6 : seg 485 B485 18 21 := segment (by decide +kernel)
theorem segB485_10 : seg 485 B485 30 33 := segment (by decide +kernel)
theorem segB485_14 : seg 485 B485 42 45 := segment (by decide +kernel)
theorem segB485_18 : seg 485 B485 54 57 := segment (by decide +kernel)
theorem segB485_22 : seg 485 B485 66 69 := segment (by decide +kernel)
theorem segB485_26 : seg 485 B485 78 81 := segment (by decide +kernel)
theorem segB485_30 : seg 485 B485 90 93 := segment (by decide +kernel)
theorem segB485_34 : seg 485 B485 102 105 := segment (by decide +kernel)
theorem segB485_38 : seg 485 B485 114 117 := segment (by decide +kernel)
theorem segB485_42 : seg 485 B485 126 129 := segment (by decide +kernel)
theorem segB485_46 : seg 485 B485 138 141 := segment (by decide +kernel)
theorem segB485_50 : seg 485 B485 150 153 := segment (by decide +kernel)
end Ultra.Sieve
