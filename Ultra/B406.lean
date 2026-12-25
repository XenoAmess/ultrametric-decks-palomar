module

public import Ultra.B406Align
public import Ultra.B406Run
public import Ultra.B406Rows0
public import Ultra.B406Rows1
public import Ultra.B406Rows2
public import Ultra.B406Rows3

@[expose] public section
namespace Ultra.Sieve
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem boundary406 : NoMix 406 :=
  certificate valid406 (finish (combine (combine (combine (combine (combine segB406_0 segB406_1) (combine segB406_2 (combine segB406_3 segB406_4))) (combine (combine segB406_5 (combine segB406_6 segB406_7)) (combine segB406_8 (combine segB406_9 segB406_10)))) (combine (combine (combine segB406_11 (combine segB406_12 segB406_13)) (combine segB406_14 (combine segB406_15 segB406_16))) (combine (combine segB406_17 (combine segB406_18 segB406_19)) (combine segB406_20 (combine segB406_21 segB406_22))))) (combine (combine (combine (combine segB406_23 segB406_24) (combine segB406_25 (combine segB406_26 segB406_27))) (combine (combine segB406_28 (combine segB406_29 segB406_30)) (combine segB406_31 (combine segB406_32 segB406_33)))) (combine (combine (combine segB406_34 (combine segB406_35 segB406_36)) (combine segB406_37 (combine segB406_38 segB406_39))) (combine (combine segB406_40 (combine segB406_41 segB406_42)) (combine segB406_43 (combine segB406_44 segB406_45))))))) align406 pass406
end Ultra.Sieve
