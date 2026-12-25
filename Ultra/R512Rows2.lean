module

public import Ultra.R512Tree

@[expose] public section
namespace Ultra.Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem segR512_2 : seg 512 R512 6 9 := segment (by decide +kernel)

theorem segR512_6 : seg 512 R512 18 21 := segment (by decide +kernel)

theorem segR512_10 : seg 512 R512 30 33 := segment (by decide +kernel)

theorem segR512_14 : seg 512 R512 42 45 := segment (by decide +kernel)

theorem segR512_18 : seg 512 R512 54 57 := segment (by decide +kernel)

theorem segR512_22 : seg 512 R512 66 69 := segment (by decide +kernel)

theorem segR512_26 : seg 512 R512 78 81 := segment (by decide +kernel)

theorem segR512_30 : seg 512 R512 90 93 := segment (by decide +kernel)

theorem segR512_34 : seg 512 R512 102 105 := segment (by decide +kernel)

theorem segR512_38 : seg 512 R512 114 117 := segment (by decide +kernel)

theorem segR512_42 : seg 512 R512 126 129 := segment (by decide +kernel)

theorem segR512_46 : seg 512 R512 138 141 := segment (by decide +kernel)

theorem segR512_50 : seg 512 R512 150 153 := segment (by decide +kernel)

theorem segR512_54 : seg 512 R512 162 165 := segment (by decide +kernel)

end Ultra.Check
