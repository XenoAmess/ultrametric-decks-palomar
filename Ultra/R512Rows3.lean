module

public import Ultra.R512Tree

@[expose] public section
namespace Ultra.Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem segR512_3 : seg 512 R512 9 12 := segment (by decide +kernel)

theorem segR512_7 : seg 512 R512 21 24 := segment (by decide +kernel)

theorem segR512_11 : seg 512 R512 33 36 := segment (by decide +kernel)

theorem segR512_15 : seg 512 R512 45 48 := segment (by decide +kernel)

theorem segR512_19 : seg 512 R512 57 60 := segment (by decide +kernel)

theorem segR512_23 : seg 512 R512 69 72 := segment (by decide +kernel)

theorem segR512_27 : seg 512 R512 81 84 := segment (by decide +kernel)

theorem segR512_31 : seg 512 R512 93 96 := segment (by decide +kernel)

theorem segR512_35 : seg 512 R512 105 108 := segment (by decide +kernel)

theorem segR512_39 : seg 512 R512 117 120 := segment (by decide +kernel)

theorem segR512_43 : seg 512 R512 129 132 := segment (by decide +kernel)

theorem segR512_47 : seg 512 R512 141 144 := segment (by decide +kernel)

theorem segR512_51 : seg 512 R512 153 156 := segment (by decide +kernel)

theorem segR512_55 : seg 512 R512 165 168 := segment (by decide +kernel)

end Ultra.Check
