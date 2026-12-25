module

public import Ultra.B485Align
public import Ultra.B485Run
public import Ultra.B485Rows0
public import Ultra.B485Rows1
public import Ultra.B485Rows2
public import Ultra.B485Rows3

@[expose] public section
namespace Ultra.Sieve
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem boundary485 : NoMix 485 :=
  certificate valid485 (finish (combine (combine (combine (combine (combine segB485_0 (combine segB485_1 segB485_2)) (combine segB485_3 (combine segB485_4 segB485_5))) (combine (combine segB485_6 (combine segB485_7 segB485_8)) (combine (combine segB485_9 segB485_10) (combine segB485_11 segB485_12)))) (combine (combine (combine segB485_13 (combine segB485_14 segB485_15)) (combine (combine segB485_16 segB485_17) (combine segB485_18 segB485_19))) (combine (combine segB485_20 (combine segB485_21 segB485_22)) (combine (combine segB485_23 segB485_24) (combine segB485_25 segB485_26))))) (combine (combine (combine (combine segB485_27 (combine segB485_28 segB485_29)) (combine segB485_30 (combine segB485_31 segB485_32))) (combine (combine segB485_33 (combine segB485_34 segB485_35)) (combine (combine segB485_36 segB485_37) (combine segB485_38 segB485_39)))) (combine (combine (combine segB485_40 (combine segB485_41 segB485_42)) (combine (combine segB485_43 segB485_44) (combine segB485_45 segB485_46))) (combine (combine segB485_47 (combine segB485_48 segB485_49)) (combine (combine segB485_50 segB485_51) (combine segB485_52 segB485_53))))))) align485 pass485
end Ultra.Sieve
