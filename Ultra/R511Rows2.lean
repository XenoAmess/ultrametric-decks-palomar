module

public import Ultra.R511Tree

@[expose] public section
namespace Ultra.Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem segR511_2 : seg 511 R511 6 9 := segment (by decide +kernel)

theorem segR511_6 : seg 511 R511 18 21 := segment (by decide +kernel)

theorem segR511_10 : seg 511 R511 30 33 := segment (by decide +kernel)

theorem segR511_14 : seg 511 R511 42 45 := segment (by decide +kernel)

theorem segR511_18 : seg 511 R511 54 57 := segment (by decide +kernel)

theorem segR511_22 : seg 511 R511 66 69 := segment (by decide +kernel)

theorem segR511_26 : seg 511 R511 78 81 := segment (by decide +kernel)

theorem segR511_30 : seg 511 R511 90 93 := segment (by decide +kernel)

theorem segR511_34 : seg 511 R511 102 105 := segment (by decide +kernel)

theorem segR511_38 : seg 511 R511 114 117 := segment (by decide +kernel)

theorem segR511_42 : seg 511 R511 126 129 := segment (by decide +kernel)

theorem segR511_46 : seg 511 R511 138 141 := segment (by decide +kernel)

theorem segR511_50 : seg 511 R511 150 153 := segment (by decide +kernel)

theorem segR511_54 : seg 511 R511 162 165 := segment (by decide +kernel)

end Ultra.Check
