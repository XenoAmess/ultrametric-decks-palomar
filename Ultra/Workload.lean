module

public import Ultra.B153
public import Ultra.B406
public import Ultra.B485
public import Ultra.Table510
public import Ultra.Table511
public import Ultra.Table512

@[expose] public section

namespace Ultra.Check
open Ultra.Sieve
def volume : Tree → ℕ × ℕ × ℕ × ℕ
  | .nil => (0,0,0,0)
  | .node _ vs l r =>
    let a := volume l
    let b := volume r
    let n := vs.length
    (n+a.1+b.1,1+a.2.1+b.2.1,max n (max a.2.2.1 b.2.2.1),
      n*(n+1)*(n+2)/6+a.2.2.2+b.2.2.2)

def sizes : Bag → ℕ × ℕ
  | .leaf _ vs =>
    let n := vs.length
    (n*(n-1)/2,n*(n-1)*(n-2)/6)
  | .pair l r => ((sizes l).1 + (sizes r).1,(sizes l).2 + (sizes r).2)

def work (g : Bag) :=
  let v := sizes g
  (v.1,v.1*(v.1-1)/2,v.2)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem workloadMixed : work keys153 = (1230,755835,575) ∧
    work keys406 = (4466,9970345,1282) ∧ work keys485 = (6725,22609450,2124) := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem workloadLocal : volume R510 = (21675,10959,12,74891) ∧
    volume R511 = (21760,15950,8,39368) ∧ volume R512 = (21845,16004,8,39583) := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

def mixedData (m : ℕ) (v : ℕ × ℕ × ℕ) :=
  ∃ (T : Tree) (S : Bag) (L : Plan), work S = v ∧ cover m T = true ∧
    fits S T = true ∧ Valid L ∧ run L (total L S) S (fun _ => 0) = true

def localData (m : ℕ) (v : ℕ × ℕ × ℕ × ℕ) :=
  ∃ T : Tree, volume T = v ∧ cover m T = true ∧ sound T = true

theorem mixedTables : mixedData 153 (1230,755835,575) ∧
    mixedData 406 (4466,9970345,1282) ∧ mixedData 485 (6725,22609450,2124) := by
  refine ⟨?_,?_,?_⟩
  · exact ⟨B153,keys153,plan153,workloadMixed.1,
      (finish (combine (combine (combine (combine segB153_0 segB153_1) (combine segB153_2 segB153_3)) (combine (combine segB153_4 segB153_5) (combine segB153_6 (combine segB153_7 segB153_8)))) (combine (combine (combine segB153_9 segB153_10) (combine segB153_11 segB153_12)) (combine (combine segB153_13 segB153_14) (combine segB153_15 (combine segB153_16 segB153_17)))))),align153,valid153,pass153⟩
  · exact ⟨B406,keys406,plan406,workloadMixed.2.1,
      (finish (combine (combine (combine (combine (combine segB406_0 segB406_1) (combine segB406_2 (combine segB406_3 segB406_4))) (combine (combine segB406_5 (combine segB406_6 segB406_7)) (combine segB406_8 (combine segB406_9 segB406_10)))) (combine (combine (combine segB406_11 (combine segB406_12 segB406_13)) (combine segB406_14 (combine segB406_15 segB406_16))) (combine (combine segB406_17 (combine segB406_18 segB406_19)) (combine segB406_20 (combine segB406_21 segB406_22))))) (combine (combine (combine (combine segB406_23 segB406_24) (combine segB406_25 (combine segB406_26 segB406_27))) (combine (combine segB406_28 (combine segB406_29 segB406_30)) (combine segB406_31 (combine segB406_32 segB406_33)))) (combine (combine (combine segB406_34 (combine segB406_35 segB406_36)) (combine segB406_37 (combine segB406_38 segB406_39))) (combine (combine segB406_40 (combine segB406_41 segB406_42)) (combine segB406_43 (combine segB406_44 segB406_45))))))),align406,valid406,pass406⟩
  · exact ⟨B485,keys485,plan485,workloadMixed.2.2,
      (finish (combine (combine (combine (combine (combine segB485_0 (combine segB485_1 segB485_2)) (combine segB485_3 (combine segB485_4 segB485_5))) (combine (combine segB485_6 (combine segB485_7 segB485_8)) (combine (combine segB485_9 segB485_10) (combine segB485_11 segB485_12)))) (combine (combine (combine segB485_13 (combine segB485_14 segB485_15)) (combine (combine segB485_16 segB485_17) (combine segB485_18 segB485_19))) (combine (combine segB485_20 (combine segB485_21 segB485_22)) (combine (combine segB485_23 segB485_24) (combine segB485_25 segB485_26))))) (combine (combine (combine (combine segB485_27 (combine segB485_28 segB485_29)) (combine segB485_30 (combine segB485_31 segB485_32))) (combine (combine segB485_33 (combine segB485_34 segB485_35)) (combine (combine segB485_36 segB485_37) (combine segB485_38 segB485_39)))) (combine (combine (combine segB485_40 (combine segB485_41 segB485_42)) (combine (combine segB485_43 segB485_44) (combine segB485_45 segB485_46))) (combine (combine segB485_47 (combine segB485_48 segB485_49)) (combine (combine segB485_50 segB485_51) (combine segB485_52 segB485_53))))))),align485,valid485,pass485⟩

theorem localTables : localData 510 (21675,10959,12,74891) ∧
    localData 511 (21760,15950,8,39368) ∧ localData 512 (21845,16004,8,39583) := by
  refine ⟨?_,?_,?_⟩
  · exact ⟨R510,workloadLocal.1,
      (finish (combine (combine (combine (combine (combine segR510_0 (combine segR510_1 segR510_2)) (combine (combine segR510_3 segR510_4) (combine segR510_5 segR510_6))) (combine (combine segR510_7 (combine segR510_8 segR510_9)) (combine (combine segR510_10 segR510_11) (combine segR510_12 segR510_13)))) (combine (combine (combine segR510_14 (combine segR510_15 segR510_16)) (combine (combine segR510_17 segR510_18) (combine segR510_19 segR510_20))) (combine (combine segR510_21 (combine segR510_22 segR510_23)) (combine (combine segR510_24 segR510_25) (combine segR510_26 segR510_27))))) (combine (combine (combine (combine segR510_28 (combine segR510_29 segR510_30)) (combine (combine segR510_31 segR510_32) (combine segR510_33 segR510_34))) (combine (combine segR510_35 (combine segR510_36 segR510_37)) (combine (combine segR510_38 segR510_39) (combine segR510_40 segR510_41)))) (combine (combine (combine segR510_42 (combine segR510_43 segR510_44)) (combine (combine segR510_45 segR510_46) (combine segR510_47 segR510_48))) (combine (combine (combine segR510_49 segR510_50) (combine segR510_51 segR510_52)) (combine (combine segR510_53 segR510_54) (combine segR510_55 segR510_56))))))),sR510⟩
  · exact ⟨R511,workloadLocal.2.1,
      (finish (combine (combine (combine (combine (combine segR511_0 (combine segR511_1 segR511_2)) (combine (combine segR511_3 segR511_4) (combine segR511_5 segR511_6))) (combine (combine segR511_7 (combine segR511_8 segR511_9)) (combine (combine segR511_10 segR511_11) (combine segR511_12 segR511_13)))) (combine (combine (combine segR511_14 (combine segR511_15 segR511_16)) (combine (combine segR511_17 segR511_18) (combine segR511_19 segR511_20))) (combine (combine segR511_21 (combine segR511_22 segR511_23)) (combine (combine segR511_24 segR511_25) (combine segR511_26 segR511_27))))) (combine (combine (combine (combine segR511_28 (combine segR511_29 segR511_30)) (combine (combine segR511_31 segR511_32) (combine segR511_33 segR511_34))) (combine (combine segR511_35 (combine segR511_36 segR511_37)) (combine (combine segR511_38 segR511_39) (combine segR511_40 segR511_41)))) (combine (combine (combine segR511_42 (combine segR511_43 segR511_44)) (combine (combine segR511_45 segR511_46) (combine segR511_47 segR511_48))) (combine (combine (combine segR511_49 segR511_50) (combine segR511_51 segR511_52)) (combine (combine segR511_53 segR511_54) (combine segR511_55 segR511_56))))))),sR511⟩
  · exact ⟨R512,workloadLocal.2.2,
      (finish (combine (combine (combine (combine (combine segR512_0 (combine segR512_1 segR512_2)) (combine (combine segR512_3 segR512_4) (combine segR512_5 segR512_6))) (combine (combine segR512_7 (combine segR512_8 segR512_9)) (combine (combine segR512_10 segR512_11) (combine segR512_12 segR512_13)))) (combine (combine (combine segR512_14 (combine segR512_15 segR512_16)) (combine (combine segR512_17 segR512_18) (combine segR512_19 segR512_20))) (combine (combine segR512_21 (combine segR512_22 segR512_23)) (combine (combine segR512_24 segR512_25) (combine segR512_26 segR512_27))))) (combine (combine (combine (combine segR512_28 (combine segR512_29 segR512_30)) (combine (combine segR512_31 segR512_32) (combine segR512_33 segR512_34))) (combine (combine segR512_35 (combine segR512_36 segR512_37)) (combine (combine segR512_38 segR512_39) (combine segR512_40 segR512_41)))) (combine (combine (combine segR512_42 (combine segR512_43 segR512_44)) (combine (combine segR512_45 segR512_46) (combine segR512_47 segR512_48))) (combine (combine (combine segR512_49 segR512_50) (combine segR512_51 segR512_52)) (combine (combine segR512_53 segR512_54) (combine segR512_55 segR512_56))))))),sR512⟩
end Ultra.Check
