module

public import Ultra.R512Rows0
public import Ultra.R512Rows1
public import Ultra.R512Rows2
public import Ultra.R512Rows3

@[expose] public section
namespace Ultra.Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem local512 : LocalFree 3 512 2 := checked sR512 (finish (combine (combine (combine (combine (combine segR512_0 (combine segR512_1 segR512_2)) (combine (combine segR512_3 segR512_4) (combine segR512_5 segR512_6))) (combine (combine segR512_7 (combine segR512_8 segR512_9)) (combine (combine segR512_10 segR512_11) (combine segR512_12 segR512_13)))) (combine (combine (combine segR512_14 (combine segR512_15 segR512_16)) (combine (combine segR512_17 segR512_18) (combine segR512_19 segR512_20))) (combine (combine segR512_21 (combine segR512_22 segR512_23)) (combine (combine segR512_24 segR512_25) (combine segR512_26 segR512_27))))) (combine (combine (combine (combine segR512_28 (combine segR512_29 segR512_30)) (combine (combine segR512_31 segR512_32) (combine segR512_33 segR512_34))) (combine (combine segR512_35 (combine segR512_36 segR512_37)) (combine (combine segR512_38 segR512_39) (combine segR512_40 segR512_41)))) (combine (combine (combine segR512_42 (combine segR512_43 segR512_44)) (combine (combine segR512_45 segR512_46) (combine segR512_47 segR512_48))) (combine (combine (combine segR512_49 segR512_50) (combine segR512_51 segR512_52)) (combine (combine segR512_53 segR512_54) (combine segR512_55 segR512_56)))))))
end Ultra.Check
