module

public import Ultra.Chunk

@[expose] public section
namespace Ultra.Sieve
open Check

abbrev Flags := Mode → ℕ

def possible (L : Plan) (past all : Flags) (a : Key) (r : Mode) :=
  fold L.p (past r &&& (all r >>> code L r a)) 6

def reject (L : Plan) (past all : Flags) (a : Key) : List Mode → ℕ → Bool
  | [], n => n == 0
  | r :: rs, n => n == 0 || reject L past all a rs (n &&& possible L past all a r)

def total (L : Plan) (T : Bag) (r : Mode) :=
  let n := flags L r T
  n ||| (n <<< (L.p*r.t))

def add (L : Plan) (past : Flags) (T : Bag) (r : Mode) :=
  past r ||| flags L r T

def run (L : Plan) (all : Flags) : Bag → Flags → Bool
  | .leaf u vs, past =>
     (block u vs).all fun a => reject L past all a L.modes ((1 <<< L.p) - 1)
  | .pair l h, past => run L all l past && run L all h (add L past l)

end Ultra.Sieve
