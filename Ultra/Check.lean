module

public import Ultra.Results

@[expose] public section

namespace Ultra.Check
open Finset
inductive Tree where
  | nil
  | node (key : ℕ) (vs : List ℕ) (l r : Tree)

def lookup : Tree → ℕ → List ℕ
  | .nil, _ => []
  | .node u vs l r, k => if k = u then vs else if k < u then lookup l k else lookup r k

def triples (vs : List ℕ) (p : ℕ → ℕ → ℕ → Bool) : Bool :=
  vs.all fun a => vs.all fun b =>
    if a ≤ b then vs.all fun c => if b ≤ c then p a b c else true
    else true

def safe (vs : List ℕ) : Bool :=
  triples vs fun a b c => vs.all fun d => vs.all fun e =>
    let f := a+b+c-(d+e)
    if d ≤ e ∧ e ≤ f then
      if a*a+b*b+c*c == d*d+e*e+f*f then
        if vs.contains f then a*a*a+b*b*b+c*c*c == d*d*d+e*e*e+f*f*f
        else true
      else true
    else true

def sound : Tree → Bool
  | .nil => true
  | .node _ vs l r => safe vs && sound l && sound r

theorem safe_lookup (T : Tree) (h : sound T = true) (k : ℕ) : safe (lookup T k) = true := by
  induction T with
  | nil => rfl
  | node u vs l r il ir =>
    simp [sound] at h
    rw [lookup]
    split_ifs
    · exact h.1.1
    · exact il h.1.2
    · exact ir h.2

def cover (m : ℕ) (T : Tree) : Bool :=
  (List.range (m/3+1)).all fun x =>
  (List.range ((m-x)/2+1)).all fun y =>
    if 0 < x ∧ x ≤ y then
      let a : Ball := ⟨x,y,m-x-y⟩
      (lookup T a.u).contains a.v
    else true

theorem covered {m : ℕ} {T : Tree} (h : cover m T = true) {a : Ball} (ha : a.valid m) :
    a.v ∈ lookup T a.u := by
  cases a with
  | mk x y z =>
    simp only [Ball.valid,Ball.size] at ha
    simp only [cover,List.all_eq_true,List.mem_range] at h
    have p := h x (by omega) y (by omega)
    simpa [ha.1,ha.2.1, show m-x-y=z by omega] using p

theorem triple_ok {L : List ℕ} {p : ℕ → ℕ → ℕ → Bool}
    (h : triples L p = true) {a b c : ℕ} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (ab : a ≤ b) (bc : b ≤ c) : p a b c = true := by
  simp only [triples,List.all_eq_true] at h
  have u := h a ha b hb
  simp only [ab,↓reduceIte] at u
  simpa [bc] using List.all_eq_true.mp u c hc

theorem order3 {L : List ℕ} {a b c : ℕ} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) :
    ∃ i ∈ L, ∃ j ∈ L, ∃ k ∈ L, i ≤ j ∧ j ≤ k ∧
      ∀ n : ℕ, (a:ℤ)^n + (b:ℤ)^n + (c:ℤ)^n = (i:ℤ)^n + (j:ℤ)^n + (k:ℤ)^n := by
  rcases le_total a b with h|h
  · rcases le_total b c with e|e
    · exact ⟨_,ha,_,hb,_,hc,h,e,fun _ => rfl⟩
    rcases le_total a c with g|g
    · exact ⟨_,ha,_,hc,_,hb,g,e,fun _ => by ring⟩
    · exact ⟨_,hc,_,ha,_,hb,g,h,fun _ => by ring⟩
  · rcases le_total a c with e|e
    · exact ⟨_,hb,_,ha,_,hc,h,e,fun _ => by ring⟩
    rcases le_total b c with g|g
    · exact ⟨_,hb,_,hc,_,ha,g,e,fun _ => by ring⟩
    · exact ⟨_,hc,_,hb,_,ha,g,h,fun _ => by ring⟩

theorem safe_cube {L : List ℕ} (h : safe L = true)
    {a b c d e f : ℕ} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (hd : d ∈ L) (he : e ∈ L) (hf : f ∈ L)
    (h1 : (a:ℤ) + b + c = (d:ℤ) + e + f)
    (h2 : (a:ℤ)^2 + (b:ℤ)^2 + (c:ℤ)^2 = (d:ℤ)^2 + (e:ℤ)^2 + (f:ℤ)^2) :
    (a:ℤ)^3 + (b:ℤ)^3 + (c:ℤ)^3 = (d:ℤ)^3 + (e:ℤ)^3 + (f:ℤ)^3 := by
  obtain ⟨a',ha',b',hb',c',hc',ab,bc,x⟩ := order3 ha hb hc
  obtain ⟨d',hd',e',he',f',hf',de,ef,y⟩ := order3 hd he hf
  have g := triple_ok h ha' hb' hc' ab bc
  simp only [List.all_eq_true] at g
  have p := g d' hd' e' he'
  rw [x,y] at h2 ⊢
  have v := (x 1).symm.trans ((show (a:ℤ)^1 + (b:ℤ)^1 + (c:ℤ)^1 = (d:ℤ)^1 + (e:ℤ)^1 + (f:ℤ)^1 by simpa using h1).trans (y 1))
  simp only [pow_one] at v
  have e1 : a'+b'+c' = d'+e'+f' := by exact_mod_cast v
  have e2 : a'*a'+b'*b'+c'*c' = d'*d'+e'*e'+f'*f' := by
    simp only [pow_two] at h2; exact_mod_cast h2
  have e3 : a'+b'+c'-(d'+e') = f' := by omega
  simp [e3, de, ef, e2, hf'] at p
  simp only [pow_succ,pow_zero,one_mul]
  exact_mod_cast p

theorem checked {m : ℕ} {T : Tree} (hs : sound T = true) (hc : cover m T = true) :
    LocalFree 3 m 2 := by
  intro s t X Y z es et hx hy ux uy pw
  apply funext
  apply powers_hist (X:=values X) (Y:=values Y) es et
  intro j hj
  by_cases low : j ≤ 2
  · exact pw j low
  have ej : j = 3 := by omega
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp es
  obtain ⟨d,e,f,de,df,ef,rfl⟩ := card_eq_three.mp et
  have h1 := pw 1 (by decide)
  have h2 := pw 2 le_rfl
  have mem {r : Ids} {Z : Host} (h : good r Z m) (u : constantU r Z z) (i) (hi : i ∈ r) :
      (Z i).v ∈ lookup T z.toNat := by
    rw [← u i hi]; simpa [U] using covered hc (h i hi)
  simp [ej,ab,ac,bc,de,df,ef,values,V] at h1 h2 ⊢
  rw [← add_assoc,← add_assoc]
  apply safe_cube (safe_lookup T hs z.toNat) (mem hx ux a (by simp)) (mem hx ux b (by simp))
    (mem hx ux c (by simp)) (mem hy uy d (by simp)) (mem hy uy e (by simp))
    (mem hy uy f (by simp)) <;> omega

end Ultra.Check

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

def Inside (a : Key) : Bag → Prop
  | .leaf u vs => a ∈ block u vs
  | .pair l r => Inside a l ∨ Inside a r

def firstKey : Bag → ℕ
  | .leaf u _ => u
  | .pair l _ => firstKey l

def seek (u : ℕ) : Bag → List ℕ
  | .leaf k vs => if u = k then vs else []
  | .pair l r => if u < firstKey r then seek u l else seek u r

def fits (S : Bag) : Tree → Bool
  | .nil => true
  | .node u vs l r =>
    (vs.length ≤ 1 || vs == seek u S) && fits S l && fits S r

end Ultra.Sieve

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

end Ultra.Check
