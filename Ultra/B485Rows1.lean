module

public import Ultra.B485Tree

@[expose] public section
namespace Ultra.Sieve
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem segB485_1 : seg 485 B485 3 6 := segment (by decide +kernel)
theorem segB485_5 : seg 485 B485 15 18 := segment (by decide +kernel)
theorem segB485_9 : seg 485 B485 27 30 := segment (by decide +kernel)
theorem segB485_13 : seg 485 B485 39 42 := segment (by decide +kernel)
theorem segB485_17 : seg 485 B485 51 54 := segment (by decide +kernel)
theorem segB485_21 : seg 485 B485 63 66 := segment (by decide +kernel)
theorem segB485_25 : seg 485 B485 75 78 := segment (by decide +kernel)
theorem segB485_29 : seg 485 B485 87 90 := segment (by decide +kernel)
theorem segB485_33 : seg 485 B485 99 102 := segment (by decide +kernel)
theorem segB485_37 : seg 485 B485 111 114 := segment (by decide +kernel)
theorem segB485_41 : seg 485 B485 123 126 := segment (by decide +kernel)
theorem segB485_45 : seg 485 B485 135 138 := segment (by decide +kernel)
theorem segB485_49 : seg 485 B485 147 150 := segment (by decide +kernel)
theorem segB485_53 : seg 485 B485 159 162 := segment (by decide +kernel)
end Ultra.Sieve
