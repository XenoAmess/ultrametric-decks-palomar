module

public import Ultra.R512Tree

@[expose] public section
namespace Ultra.Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem segR512_1 : seg 512 R512 3 6 := segment (by decide +kernel)

theorem segR512_5 : seg 512 R512 15 18 := segment (by decide +kernel)

theorem segR512_9 : seg 512 R512 27 30 := segment (by decide +kernel)

theorem segR512_13 : seg 512 R512 39 42 := segment (by decide +kernel)

theorem segR512_17 : seg 512 R512 51 54 := segment (by decide +kernel)

theorem segR512_21 : seg 512 R512 63 66 := segment (by decide +kernel)

theorem segR512_25 : seg 512 R512 75 78 := segment (by decide +kernel)

theorem segR512_29 : seg 512 R512 87 90 := segment (by decide +kernel)

theorem segR512_33 : seg 512 R512 99 102 := segment (by decide +kernel)

theorem segR512_37 : seg 512 R512 111 114 := segment (by decide +kernel)

theorem segR512_41 : seg 512 R512 123 126 := segment (by decide +kernel)

theorem segR512_45 : seg 512 R512 135 138 := segment (by decide +kernel)

theorem segR512_49 : seg 512 R512 147 150 := segment (by decide +kernel)

theorem segR512_53 : seg 512 R512 159 162 := segment (by decide +kernel)

end Ultra.Check
