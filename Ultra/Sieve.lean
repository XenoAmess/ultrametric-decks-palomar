module

public import Ultra.Chunk

@[expose] public section
namespace Ultra.Sieve
open Check

structure Key where
  u : ℕ
  d : ℕ
  e : ℕ

def key (u x y : ℕ) : Key := ⟨u, x-y, x*x-y*y⟩

def Matches (a b c : Key) : Prop :=
  a.d+b.d = c.d ∧ a.u*a.d + b.u*b.d = c.u*c.d ∧ a.e + b.e = c.e

structure Map3 where
  x : ℕ
  y : ℕ
  z : ℕ

structure Mode where
  t : ℕ
  extra : Map3

structure Plan where
  p : ℕ
  base : Map3
  modes : List Mode

def dot (f : Map3) (a : Key) : ℕ :=
  f.x*a.d + f.y*(a.u*a.d) + f.z*a.e

def code (L : Plan) (r : Mode) (a : Key) :=
  (dot L.base a + L.p * dot r.extra a) % (L.p*r.t)

def low (L : Plan) (a : Key) := dot L.base a % L.p

def fold (p n : ℕ) : ℕ → ℕ
  | 0 => n
  | e+1 => fold p (n ||| (n >>> (p * 2^e))) e

abbrev Flags := Mode → ℕ

def possible (L : Plan) (past all : Flags) (a : Key) (r : Mode) :=
  fold L.p (past r &&& (all r >>> code L r a)) 6

def reject (L : Plan) (past all : Flags) (a : Key) : List Mode → ℕ → Bool
  | [], n => n == 0
  | r :: rs, n => n == 0 || reject L past all a rs (n &&& possible L past all a r)

def block (u : ℕ) (vs : List ℕ) : List Key :=
  vs.flatMap fun x => (vs.filter (· < x)).map (key u x)

def mark (L : Plan) (r : Mode) (V : List Key) : ℕ :=
  V.foldr (fun a n => (1 <<< code L r a) ||| n) 0

inductive Bag where
  | leaf (u : ℕ) (vs : List ℕ)
  | pair (l r : Bag)

def flags (L : Plan) (r : Mode) : Bag → ℕ
  | .leaf u vs => mark L r (block u vs)
  | .pair l h => flags L r l ||| flags L r h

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
