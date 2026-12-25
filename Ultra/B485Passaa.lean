module

public import Ultra.B485Keys
public import Ultra.B406
public import Ultra.Table510
public import Ultra.Table511
public import Ultra.Table512

@[expose] public section
namespace Ultra.Sieve
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def halves : Bag → Bag × Bag
  | .pair a b => (a,b)
  | g => (g,g)
def planOK (g : Bag) (s : Flags) := run plan485 (total plan485 keys485) g s = true
theorem both {a b : Bag} {s : Flags} (x : planOK a s) (y : planOK b (add plan485 s a)) :
    planOK (.pair a b) s := by unfold planOK at *; rw [run,Bool.and_eq_true]; exact ⟨x,y⟩
def g0 := keys485
def f0 : Flags := fun _ => 0
def g0a := (halves g0).1
def g0b := (halves g0).2
def f0a := f0
def f0b := add plan485 f0 g0a
def g0aa := (halves g0a).1
def g0ab := (halves g0a).2
def f0aa := f0a
def f0ab := add plan485 f0a g0aa
def g0ba := (halves g0b).1
def g0bb := (halves g0b).2
def f0ba := f0b
def f0bb := add plan485 f0b g0ba
theorem subaa : planOK g0aa f0aa := by unfold planOK; decide +kernel
end Ultra.Sieve
