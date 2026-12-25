module

public import Ultra.R512Tree

@[expose] public section
namespace Ultra.Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem segR512_0 : seg 512 R512 0 3 := segment (by decide +kernel)

theorem segR512_4 : seg 512 R512 12 15 := segment (by decide +kernel)

theorem segR512_8 : seg 512 R512 24 27 := segment (by decide +kernel)

theorem segR512_12 : seg 512 R512 36 39 := segment (by decide +kernel)

theorem segR512_16 : seg 512 R512 48 51 := segment (by decide +kernel)

theorem segR512_20 : seg 512 R512 60 63 := segment (by decide +kernel)

theorem segR512_24 : seg 512 R512 72 75 := segment (by decide +kernel)

theorem segR512_28 : seg 512 R512 84 87 := segment (by decide +kernel)

theorem segR512_32 : seg 512 R512 96 99 := segment (by decide +kernel)

theorem segR512_36 : seg 512 R512 108 111 := segment (by decide +kernel)

theorem segR512_40 : seg 512 R512 120 123 := segment (by decide +kernel)

theorem segR512_44 : seg 512 R512 132 135 := segment (by decide +kernel)

theorem segR512_48 : seg 512 R512 144 147 := segment (by decide +kernel)

theorem segR512_52 : seg 512 R512 156 159 := segment (by decide +kernel)

theorem segR512_56 : seg 512 R512 168 171 := segment (by decide +kernel)

end Ultra.Check
