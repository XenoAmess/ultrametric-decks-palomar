module

public import Ultra.B153Align
public import Ultra.B153Run
public import Ultra.B153Rows0

@[expose] public section
namespace Ultra.Sieve
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem boundary153 : NoMix 153 :=
  certificate valid153 (finish (combine (combine (combine (combine segB153_0 segB153_1) (combine segB153_2 segB153_3)) (combine (combine segB153_4 segB153_5) (combine segB153_6 (combine segB153_7 segB153_8)))) (combine (combine (combine segB153_9 segB153_10) (combine segB153_11 segB153_12)) (combine (combine segB153_13 segB153_14) (combine segB153_15 (combine segB153_16 segB153_17)))))) align153 pass153
end Ultra.Sieve
