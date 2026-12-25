module

public import Ultra.B485Tree

@[expose] public section
namespace Ultra.Sieve
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem segB485_0 : seg 485 B485 0 3 := segment (by decide +kernel)
theorem segB485_4 : seg 485 B485 12 15 := segment (by decide +kernel)
theorem segB485_8 : seg 485 B485 24 27 := segment (by decide +kernel)
theorem segB485_12 : seg 485 B485 36 39 := segment (by decide +kernel)
theorem segB485_16 : seg 485 B485 48 51 := segment (by decide +kernel)
theorem segB485_20 : seg 485 B485 60 63 := segment (by decide +kernel)
theorem segB485_24 : seg 485 B485 72 75 := segment (by decide +kernel)
theorem segB485_28 : seg 485 B485 84 87 := segment (by decide +kernel)
theorem segB485_32 : seg 485 B485 96 99 := segment (by decide +kernel)
theorem segB485_36 : seg 485 B485 108 111 := segment (by decide +kernel)
theorem segB485_40 : seg 485 B485 120 123 := segment (by decide +kernel)
theorem segB485_44 : seg 485 B485 132 135 := segment (by decide +kernel)
theorem segB485_48 : seg 485 B485 144 147 := segment (by decide +kernel)
theorem segB485_52 : seg 485 B485 156 159 := segment (by decide +kernel)
end Ultra.Sieve
