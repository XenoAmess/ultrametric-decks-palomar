module
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Sym.Card
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Minimum Reconstruction Orders for Three-Level Ultrametric Spaces
Statements for the v1 preprint https://doi.org/10.5281/zenodo.25635367.
The type Ball stores three occupancies. The final thresholds are in Ultra,
the geometry in Ultra.Geo and subset frequencies in Ultra.Cards. -/
@[expose] public section
-- Ultra.Injection
namespace Ultra
open Finset
abbrev Ids := Finset ℕ
variable {A : Type}
structure Test (A : Type) where
  w : ℕ
  f : A → ℤ
def wt (l : List (Test A)) := (l.map Test.w).sum
theorem wt_cons (a : Test A) (l) : wt (a :: l) = a.w + wt l := by sorry
def one (s : Ids) (X : ℕ → A) (f : A → ℤ) := ∑ i ∈ s, f (X i)
def inj (X : ℕ → A) (s : Ids) : List (Test A) → ℤ
  | [] => 1
  | a :: l => ∑ i ∈ s, a.f (X i) * inj X (s.erase i) l
def fuse (a b : Test A) : Test A := ⟨a.w+b.w, fun x => a.f x * b.f x⟩
def replaceOne (a : Test A) : List (Test A) → List (List (Test A))
  | [] => []
  | b :: l => (fuse a b :: l) :: (replaceOne a l).map (b :: ·)
theorem swap_slots (X : ℕ → A) (s : Ids) (a b : Test A) (l) : inj X s (a :: b :: l) = inj X s (b :: a :: l) := by sorry
theorem exchange (s : Ids) (l : List A) (f : ℕ → A → ℤ) : (∑ i ∈ s, (l.map (f i)).sum) = (l.map fun a => ∑ i ∈ s, f i a).sum := by sorry
theorem extend (X : ℕ → A) (s : Ids) (a : Test A) (l) : one s X a.f * inj X s l = inj X s (a :: l) + ((replaceOne a l).map (inj X s)).sum := by sorry
theorem replace_spec {P : Test A → Prop} (hp : ∀ a b, P a → P b → P (fuse a b)) (a : Test A) (ha : P a) (l : List (Test A)) (hl : ∀ b ∈ l, P b) (r : List (Test A)) (hr : r ∈ replaceOne a l) : r.length = l.length ∧ wt r = a.w + wt l ∧ ∀ b ∈ r, P b := by sorry
theorem transfer {P : Test A → Prop} (hp : ∀ a b, P a → P b → P (fuse a b)) {s t : Ids} {X Y : ℕ → A} {k : ℕ} (eq : ∀ a, P a → a.w ≤ k → one s X a.f = one t Y a.f) (l : List (Test A)) (hl : ∀ b ∈ l, P b) (hw : wt l ≤ k) : inj X s l = inj Y t l := by sorry
end Ultra
-- Ultra.Power
namespace Ultra
open Finset
def atom : Test ℤ := ⟨1, id⟩
theorem top (s : Ids) (X : ℕ → ℤ) (n : ℕ) (hn : s.card = n) : inj X s (List.replicate n atom) = (n.factorial : ℤ) * ∏ i ∈ s, X i := by sorry
def Powers (s t : Ids) (X Y : ℕ → ℤ) (n : ℕ) :=
  ∀ j ≤ n, ∑ i ∈ s, X i ^ j = ∑ i ∈ t, Y i ^ j
variable {s t : Ids} {X Y : ℕ → ℤ} {n : ℕ}
theorem shift (h : Powers s t X Y n) (c : ℤ) : Powers s t (fun i => X i - c) (fun i => Y i - c) n := by sorry
theorem product_eq (hs : s.card = n) (ht : t.card = n) (h : Powers s t X Y n) : ∏ i ∈ s, X i = ∏ i ∈ t, Y i := by sorry
def hist (s : Ids) (X : ℕ → ℤ) (x : ℤ) := (s.filter fun i => X i = x).card
theorem powers_hist (hs : s.card = n) (ht : t.card = n) (h : Powers s t X Y n) : ∀ x, hist s X x = hist t Y x := by sorry
end Ultra
-- Ultra.Form
namespace Ultra
structure Ball where
  x : ℕ
  y : ℕ
  z : ℕ
  deriving DecidableEq, Repr
def Ball.size (a : Ball) := a.x + a.y + a.z
def Ball.valid (a : Ball) (m : ℕ) :=
  0 < a.x ∧ a.x ≤ a.y ∧ a.y ≤ a.z ∧ a.size = m
def Ball.u (a : Ball) := a.x * a.y + a.y * a.z + a.z * a.x
def Ball.v (a : Ball) := a.x * a.y * a.z
open Finset
abbrev Host := ℕ → Ball
abbrev FunB := Ball → ℤ
def U (a : Ball) : ℤ := a.u
def V (a : Ball) : ℤ := a.v
def good (s : Ids) (X : Host) (m : ℕ) := ∀ i ∈ s, (X i).valid m
def term (i j : ℕ) (a : Ball) : ℤ := U a ^ i * V a ^ j
def Moments (s t : Ids) (X Y : Host) (k : ℕ) :=
  ∀ i j, 2*i+3*j ≤ k → one s X (term i j) = one t Y (term i j)
inductive Form (m : ℕ) : ℕ → FunB → Prop
| mono (i j : ℕ) : Form m (2*i+3*j) (term i j)
| sub {n f g} : Form m n f → Form m n g → Form m n (fun a => f a - g a)
| add {n f g} : Form m n f → Form m n g → Form m n (fun a => f a + g a)
| smul (c : ℤ) {n f} : Form m n f → Form m n (fun a => c * f a)
| weaken {n d f g} : Form m n f → n ≤ d → (∀ a, a.valid m → f a = g a) → Form m d g
variable {m n d k : ℕ} {s t : Ids} {X Y : Host} {f g : FunB}
theorem Form.up (h : Form m n f) (e : n ≤ d) : Form m d f := by sorry
theorem Form.agree (hf : Form m n f) (hx : good s X m) (hy : good t Y m) (h : Moments s t X Y k) (hn : n ≤ k) : one s X f = one t Y f := by sorry
theorem Form.timesTerm (hf : Form m n f) (i j : ℕ) : Form m (n+(2*i+3*j)) (fun a => f a * term i j a) := by sorry
theorem Form.mul (hf : Form m n f) (hg : Form m d g) : Form m (n+d) (fun a => f a * g a) := by sorry
abbrev ZF := ℤ → ℤ
def sym (f g h : ZF) (a : Ball) : ℤ :=
  f a.x * (g a.y * h a.z + g a.z * h a.y) +
  f a.y * (g a.z * h a.x + g a.x * h a.z) +
  f a.z * (g a.x * h a.y + g a.y * h a.x)
def pw (r : ℕ) : ZF := fun x => x^r
def ps (r : ℕ) (a : Ball) : ℤ := pw r a.x + pw r a.y + pw r a.z
theorem valid_size {a : Ball} (ha : a.valid m) : (m : ℤ) = a.x + (a.y : ℤ) + a.z := by sorry
theorem psForm (m r : ℕ) : Form m r (ps r) := by sorry
theorem symForm (m i j k : ℕ) : Form m (i+j+k) (sym (pw i) (pw j) (pw k)) := by sorry
end Ultra
-- Ultra.Basis
namespace Ultra
open Finset
def fall : ℕ → ZF
  | 0 => fun _ => 1
  | n+1 => fun x => (x-n) * fall n x
theorem fall_nat (r x : ℕ) : fall r x = (x.descFactorial r : ℤ) := by sorry
def mix (p q : ℕ) : ZF := fun x => x^p * fall q x
theorem rotate (f g h : ZF) : sym f g h = sym g h f := by sorry
theorem rec_sym (p q : ℕ) (g h : ZF) : sym (mix p (q+1)) g h = fun a => sym (mix (p+1) q) g h a - q * sym (mix p q) g h a := by sorry
theorem rec_rev (p q : ℕ) (g h : ZF) : sym (mix (p+1) q) g h = fun a => sym (mix p (q+1)) g h a + q * sym (mix p q) g h a := by sorry
theorem descend {m b : ℕ} {g h : ZF} (e : ∀ r, Form m (r+b) (sym (pw r) g h)) (n : ℕ) : Form m (n+b) (sym (fall n) g h) := by sorry
theorem fallForm (m i j k : ℕ) : Form m (i+j+k) (sym (fall i) (fall j) (fall k)) := by sorry
variable {s t : Ids} {X Y : Host} {k b : ℕ}
def Match (s t : Ids) (X Y : Host) (f : FunB) := one s X f = one t Y f
theorem ascend {g h : ZF} (e : ∀ r, r+b ≤ k → Match s t X Y (sym (fall r) g h)) (n : ℕ) (hn : n+b ≤ k) : Match s t X Y (sym (pw n) g h) := by sorry
def Rows (s t : Ids) (X Y : Host) (k : ℕ) :=
  ∀ i j l, i+j+l ≤ k → Match s t X Y (sym (fall i) (fall j) (fall l))
theorem row_pw (e : Rows s t X Y k) (i j l : ℕ) (h : i+j+l ≤ k) : Match s t X Y (sym (pw i) (pw j) (pw l)) := by sorry
def mixed (i j a b c : ℕ) (x : Ball) :=
  term i j x * sym (pw a) (pw b) (pw c) x
theorem mulV (i j a b c : ℕ) : mixed i (j+1) a b c = mixed i j (a+1) (b+1) (c+1) := by sorry
theorem mulU (i j a b c : ℕ) : mixed (i+1) j a b c = fun x => mixed i j (a+1) (b+1) c x + mixed i j a (b+1) (c+1) x + mixed i j (a+1) b (c+1) x := by sorry
theorem rows_moments (e : Rows s t X Y k) : Moments s t X Y k := by sorry
end Ultra
namespace Ultra.Sieve
def fold (p n : ℕ) : ℕ → ℕ
  | 0 => n
  | e+1 => fold p (n ||| (n >>> (p * 2^e))) e
end Ultra.Sieve
-- Ultra.Deck
namespace Ultra
open Finset
def slot (p : Ball) : Test Ball := ⟨p.size, sym (fall p.x) (fall p.y) (fall p.z)⟩
def cost (l : List Ball) := wt (l.map slot)
def count (s : Ids) (X : Host) (l : List Ball) := inj X s (l.map slot)
def Deck (s t : Ids) (X Y : Host) (k : ℕ) :=
  ∀ l, cost l = k → count s X l = count t Y l
variable {s t : Ids} {X Y : Host} {k m : ℕ}
theorem cost_cons (p : Ball) (l) : cost (p :: l) = p.size + cost l := by sorry
theorem count_cons (s : Ids) (X : Host) (p : Ball) (l) : count s X (p :: l) = ∑ i ∈ s, (slot p).f (X i) * count (s.erase i) X l := by sorry
def rise (p : Ball) : List Ball :=
  [⟨p.x+1,p.y,p.z⟩,⟨p.x,p.y+1,p.z⟩,⟨p.x,p.y,p.z+1⟩]
theorem rise_sum (p a : Ball) (ha : a.valid m) : ((rise p).map (fun q => (slot q).f a)).sum = (m - (p.size:ℤ)) * (slot p).f a := by sorry
def inc : List Ball → List (List Ball)
  | [] => []
  | p :: l => (rise p).map (· :: l) ++ (inc l).map (p :: ·)
theorem cost_inc {l r} (h : r ∈ inc l) : cost r = cost l + 1 := by sorry
theorem inc_sum (hx : good s X m) (l : List Ball) : ((inc l).map (count s X)).sum = ((l.length:ℤ)*m - cost l) * count s X l := by sorry
def unitRow : Ball := ⟨1,0,0⟩
theorem fresh (hx : good s X m) (l : List Ball) : count s X (l ++ [unitRow]) = 2 * m * ((s.card:ℤ) - l.length) * count s X l := by sorry
theorem step (hx : good s X m) (l : List Ball) : 2 * ((s.card:ℤ)*m - cost l) * count s X l = count s X (l ++ [unitRow]) + 2 * ((inc l).map (count s X)).sum := by sorry
theorem lower (hx : good s X m) (hy : good t Y m) (he : s.card = t.card) (hk : k+1 ≤ s.card*m) (e : Deck s t X Y (k+1)) : Deck s t X Y k := by sorry
theorem deck_rows (hx : good s X m) (hy : good t Y m) (he : s.card = t.card) (hk : k ≤ s.card*m) (e : Deck s t X Y k) : Rows s t X Y k := by sorry
theorem moments_deck (hx : good s X m) (hy : good t Y m) (h : Moments s t X Y k) : Deck s t X Y k := by sorry
theorem deck_iff (hx : good s X m) (hy : good t Y m) (he : s.card = t.card) (hk : k ≤ s.card*m) : Deck s t X Y k ↔ Moments s t X Y k := by sorry
end Ultra
-- Ultra.Fibres
namespace Ultra
open Finset
def fibre (s : Ids) (X : Host) (z : ℤ) := s.filter fun i => U (X i) = z
def values (X : Host) := fun i => V (X i)
def mult (s : Ids) (X : Host) (z : ℤ) := hist (fibre s X z) (values X)
def localSum (s : Ids) (X : Host) (z : ℤ) (j : ℕ) :=
  ∑ i ∈ fibre s X z, (values X i)^j
def Iso (s t : Ids) (X Y : Host) := ∀ z, mult s X z = mult t Y z
variable {m k : ℕ} {s t : Ids} {X Y : Host}
theorem ball_unique {a b : Ball} (ha : a.valid m) (hb : b.valid m) (u : U a = U b) (v : V a = V b) : a = b := by sorry
theorem iso_hist (hx : good s X m) (hy : good t Y m) : Iso s t X Y ↔ ∀ a : Ball, (s.filter fun i => X i = a).card = (t.filter fun i => Y i = a).card := by sorry
theorem sum_by_value (r : Ids) (F : ℕ → ℤ) (D : Finset ℤ) (h : ∀ i ∈ r, F i ∈ D) (j : ℕ) : ∑ i ∈ r, F i ^ j = ∑ z ∈ D, (hist r F z : ℤ) * z^j := by sorry
theorem local_eq {z : ℤ} (e : mult s X z = mult t Y z) (j : ℕ) : localSum s X z j = localSum t Y z j := by sorry
theorem same_size (he : s.card = t.card) (hk : 2*s.card ≤ k) (h : Moments s t X Y k) : ∀ z, (fibre s X z).card = (fibre t Y z).card := by sorry
theorem by_fibres (s : Ids) (X : Host) {D : Finset ℤ} (hd : ∀ i ∈ s, U (X i) ∈ D) (i j : ℕ) : one s X (term i j) = ∑ z ∈ D, z^i * localSum s X z j := by sorry
theorem local_moments (h : ∀ z j, 3*j ≤ k → localSum s X z j = localSum t Y z j) : Moments s t X Y k := by sorry
end Ultra
-- Ultra.High
namespace Ultra
open Finset
variable {m k : ℕ} {s t : Ids} {X Y : Host}
theorem separate (D : Finset ℤ) (f : ℤ → ℤ) (h : ∀ i < D.card, ∑ z ∈ D, z^i * f z = 0) : ∀ z ∈ D, f z = 0 := by sorry
def Nodes (s t : Ids) (X Y : Host) :=
  s.image (fun r => U (X r)) ∪ t.image (fun r => U (Y r))
noncomputable def changed (s t : Ids) (X Y : Host) : Finset ℤ := by
  classical
  exact (Nodes s t X Y).filter (fun z => mult s X z ≠ mult t Y z)
theorem mem_changed (z : ℤ) : z ∈ changed s t X Y ↔ mult s X z ≠ mult t Y z := by sorry
theorem isolate (h : Moments s t X Y k) (j : ℕ) (hw : ∀ i < (changed s t X Y).card, 2*i+3*j ≤ k) : ∀ z ∈ changed s t X Y, localSum s X z j = localSum t Y z j := by sorry
theorem obstruction (h : Moments s t X Y k) (hs : ∀ z, (fibre s X z).card = (fibre t Y z).card) (ne : ¬ Iso s t X Y) : ∃ z ∈ changed s t X Y, (changed s t X Y).card * (fibre s X z).card ≤ s.card ∧ k + 2 < 2*(changed s t X Y).card + 3*(fibre s X z).card := by sorry
theorem only_one (he : s.card = t.card) (hk : 2*s.card+1 ≤ k) (h : Moments s t X Y k) : (changed s t X Y).card ≤ 1 := by sorry
theorem high_iff (hx : good s X m) (hy : good t Y m) (he : s.card = t.card) (hk : 2*s.card+1 ≤ k) (hn : k ≤ s.card*m) : Deck s t X Y k ↔ ∀ z j, 3*j ≤ k → localSum s X z j = localSum t Y z j := by sorry
theorem full (hx : good s X m) (hy : good t Y m) (he : s.card = t.card) (hb : 1 ≤ s.card) (hm : 3 ≤ m) (e : Deck s t X Y (3*s.card)) : Iso s t X Y := by sorry
end Ultra
-- Ultra.Top
namespace Ultra
open Finset
def constantU (s : Ids) (X : Host) (z : ℤ) := ∀ i ∈ s, U (X i) = z
def Critical (s t : Ids) (X Y : Host) :=
  ∃ z, constantU s X z ∧ constantU t Y z ∧
    hist s (values X) ≠ hist t (values Y) ∧
    ∀ j < s.card, ∑ i ∈ s, values X i ^ j = ∑ i ∈ t, values Y i ^ j
variable {m k : ℕ} {s t : Ids} {X Y : Host}
theorem large_fibre (hx : good s X m) (hy : good t Y m) (he : s.card = t.card) (hk : 2*s.card+1 ≤ k) (hn : k ≤ s.card*m) (e : Deck s t X Y k) {z} (hz : mult s X z ≠ mult t Y z) : k < 3*(fibre s X z).card := by sorry
theorem critical_iff (hx : good s X m) (hy : good t Y m) (he : s.card = t.card) (hb : 2 ≤ s.card) (hm : 3 ≤ m) (hk : 2*s.card+1 ≤ k) (hl : 3*(s.card-1) ≤ k) (hu : k < 3*s.card) : Deck s t X Y k ∧ ¬ Iso s t X Y ↔ Critical s t X Y := by sorry
theorem nonconstant (hx : good s X m) (hy : good t Y m) (he : s.card = t.card) (hk : 2*s.card+1 ≤ k) (hn : k ≤ s.card*m) (hl : 3*(s.card-1) ≤ k) (nc : ∀ z, ¬ constantU s X z) (e : Deck s t X Y k) : Iso s t X Y := by sorry
theorem plateau (hx : good s X m) (hy : good t Y m) (he : s.card = t.card) (hk : 2*s.card+1 ≤ k) (hn : k ≤ s.card*m) (e : Deck s t X Y k) : Deck s t X Y (k / 3 * 3 + 2) := by sorry
end Ultra
-- Ultra.Local
namespace Ultra
open Finset
variable {m k b : ℕ} {s t : Ids} {X Y : Host}
def Recovers (b m k : ℕ) :=
  ∀ {s t : Ids} {X Y : Host}, s.card = b → t.card = b → good s X m → good t Y m →
    Deck s t X Y k → Iso s t X Y
def LocalFree (b m d : ℕ) :=
  ∀ {s t : Ids} {X Y : Host} {z}, s.card = b → t.card = b → good s X m → good t Y m →
    constantU s X z → constantU t Y z → Powers s t (values X) (values Y) d →
      hist s (values X) = hist t (values Y)
def fill (X : Host) (z : ℤ) (a : Ball) : Host :=
  fun i => if U (X i) = z then X i else a
theorem fill_sum (s : Ids) (X : Host) (z : ℤ) (a : Ball) (f : ℤ → ℤ) : ∑ i ∈ s, f (values (fill X z a) i) = (∑ i ∈ fibre s X z, f (values X i)) + ((s.card:ℤ) - (fibre s X z).card) * f (V a) := by sorry
theorem fill_good (hx : good s X m) (z : ℤ) {a : Ball} (ha : a.valid m) : good s (fill X z a) m := by sorry
theorem fill_constant (s : Ids) (X : Host) (z : ℤ) {a : Ball} (ha : U a = z) : constantU s (fill X z a) z := by sorry
theorem local_criterion (hk : 2*b+1 ≤ k) (hn : k ≤ b*m) : Recovers b m k ↔ LocalFree b m (k/3) := by sorry
theorem monotone (h : Recovers b m k) {j} (hkj : k ≤ j) (hj : j ≤ b*m) : Recovers b m j := by sorry
def Minimum (b m k : ℕ) :=
  0 < k ∧ k ≤ b*m ∧ Recovers b m k ∧ ∀ j, 0 < j → j < k → ¬ Recovers b m j
theorem minimum_of_pred (hk : 0 < k) (hn : k ≤ b*m) (h : Recovers b m k) (p : ¬ Recovers b m (k-1)) : Minimum b m k := by sorry
end Ultra
-- Ultra.Cap
namespace Ultra
open Finset
def predFall (n : ℕ) : ZF := fun x => fall n (x-1)
theorem pred_rec (n : ℕ) (x : ℤ) : fall (n+1) x - (n+1:ℕ) * fall n (x-1) = fall (n+1) (x-1) := by sorry
variable {m k b : ℕ} {s t : Ids} {X Y : Host}
theorem pred_one {g h : ZF} (e : ∀ r, r+b ≤ k → Match s t X Y (sym (fall r) g h)) (n : ℕ) (hn : n+b ≤ k) : Match s t X Y (sym (predFall n) g h) := by sorry
def delta (p : Ball) := sym (predFall (p.x-1)) (predFall (p.y-1)) (predFall (p.z-1))
theorem delta_match (e : Rows s t X Y k) (p : Ball) (hp : p.valid m) (hm : m ≤ k+3) : Match s t X Y (delta p) := by sorry
theorem pf_nat (n x : ℕ) (hx : 0 < x) : predFall (n-1) x = ((x-1).descFactorial (n-1):ℤ) := by sorry
theorem pf_pos (n x : ℕ) (hx : 0 < x) (h : n ≤ x) : 0 < predFall (n-1) x := by sorry
theorem pf_nonneg (n x : ℕ) (hx : 0 < x) : 0 ≤ predFall (n-1) x := by sorry
theorem pf_le {n x : ℕ} (hx : 0 < x) (h : predFall (n-1) x ≠ 0) : n ≤ x := by sorry
theorem delta_pos {p : Ball} (hp : p.valid m) : 0 < delta p p := by sorry
theorem delta_support {p a : Ball} (hp : p.valid m) (ha : a.valid m) (h : delta p a ≠ 0) : a = p := by sorry
theorem cap (hx : good s X m) (hy : good t Y m) (he : s.card = t.card) (hn : k ≤ s.card*m) (hk : m ≤ k+3) (e : Deck s t X Y k) : Iso s t X Y := by sorry
end Ultra
-- Ultra.Trade
namespace Ultra
open Finset
def norm (a : Ball) : Ball :=
  if a.x ≤ a.y then
    if a.y ≤ a.z then a
    else if a.x ≤ a.z then ⟨a.x,a.z,a.y⟩ else ⟨a.z,a.x,a.y⟩
  else if a.x ≤ a.z then ⟨a.y,a.x,a.z⟩
    else if a.y ≤ a.z then ⟨a.y,a.z,a.x⟩ else ⟨a.z,a.y,a.x⟩
theorem norm_valid (a : Ball) (h : 0 < a.x ∧ 0 < a.y ∧ 0 < a.z) : (norm a).valid a.size := by sorry
theorem norm_sym (a : Ball) (f g h : ZF) : sym f g h (norm a) = sym f g h a := by sorry
def join (d : ℕ) (X Y : Host) : Host := fun i => if i < d then X i else Y (i-d)
def left (a : Ball) : Ball := ⟨a.x+1,a.y,a.z⟩
def right (a : Ball) : Ball := ⟨a.x,a.y,a.z+1⟩
def side : ℕ → Bool → Host
  | 0, b => fun _ => if b then ⟨2,1,1⟩ else ⟨1,2,1⟩
  | n+1, b => join (2^n) (left ∘ side n b) (right ∘ side n (!b))
theorem bounds (n : ℕ) (b : Bool) (i : ℕ) :
    let a := side n b i
    0 < a.x ∧ 0 < a.y ∧ 0 < a.z ∧ a.size = n+4 ∧
      a.x ≤ n+2 ∧ a.y ≤ 2 ∧ a.z ≤ n+1 ∧ (b = false → a.x ≤ n+1) := by sorry
theorem join_one (d : ℕ) (X Y : Host) (f : FunB) : one (range (d+d)) (join d X Y) f = one (range d) X f + one (range d) Y f := by sorry
def mon (p q r : ℕ) (a : Ball) : ℤ := fall p a.x * fall q a.y * fall r a.z
theorem plus_fall (x p : ℕ) : fall p (x+1:ℕ) = fall p x + p * fall (p-1) x := by sorry
def measure (n : ℕ) (b : Bool) (f : FunB) := one (range (2^n)) (side n b) f
theorem split_sum (n : ℕ) (b : Bool) (p q r : ℕ) : measure (n+1) b (mon p q r) = measure n b (mon p q r) + (p:ℤ)*measure n b (mon (p-1) q r) + (measure n (!b) (mon p q r) + (r:ℤ)*measure n (!b) (mon p q (r-1))) := by sorry
theorem vanish (n p q r : ℕ) (h : p+q+r ≤ n) : measure n true (mon p q r) = measure n false (mon p q r) := by sorry
def family (n : ℕ) (b : Bool) := norm ∘ side n b
theorem family_good (n : ℕ) (b : Bool) : good (range (2^n)) (family n b) (n+4) := by sorry
theorem family_rows (n : ℕ) : Rows (range (2^n)) (range (2^n)) (family n true) (family n false) n := by sorry
theorem max_at_zero (n : ℕ) : (side n true 0).x = n+2 := by sorry
theorem norm_max (a : Ball) : (norm a).z = max a.x (max a.y a.z) := by sorry
theorem family_ne (n : ℕ) (hn : 1 ≤ n) : ¬ Iso (range (2^n)) (range (2^n)) (family n true) (family n false) := by sorry
end Ultra
-- Ultra.Examples
namespace Ultra
open Finset
def row3 (a b c : Ball) (d i : ℕ) : Ball :=
  let q := if i = 0 then a else if i = 1 then b else c
  ⟨q.x + d,q.y + d,q.z + d⟩
def A := row3 ⟨1,65,90⟩ ⟨19,35,102⟩ ⟨28,59,69⟩
def B := row3 ⟨14,39,103⟩ ⟨2,69,85⟩ ⟨35,45,76⟩
def C := row3 ⟨26,88,295⟩ ⟨21,108,280⟩ ⟨1,194,214⟩
def D := row3 ⟨40,71,298⟩ ⟨10,126,273⟩ ⟨4,176,229⟩
def E := row3 ⟨4,211,273⟩ ⟨19,191,278⟩ ⟨85,105,298⟩
def F := row3 ⟨1,228,259⟩ ⟨26,173,289⟩ ⟨70,123,295⟩
def G := row3 ⟨2,9,16⟩ ⟨2,9,16⟩ ⟨2,9,16⟩
def H := row3 ⟨1,12,14⟩ ⟨4,6,17⟩ ⟨4,6,17⟩
def sharp (b m k : ℕ) (X Y : Host) :=
  good (range b) X m ∧ good (range b) Y m ∧
  Deck (range b) (range b) X Y (k-1) ∧ ¬ Deck (range b) (range b) X Y k
theorem iso_deck {s t : Ids} {X Y : Host} {m : ℕ} (hx : good s X m) (hy : good t Y m) (e : Iso s t X Y) (k : ℕ) : Deck s t X Y k := by sorry
theorem sharp_ne {b m k : ℕ} {X Y : Host} (h : sharp b m k X Y) : ¬ Iso (range b) (range b) X Y := by sorry
def witness (m : ℕ) (X Y : Host) :=
  sharp 3 m 7 X Y ∧ (∀ z, ¬ constantU (range 3) X z) ∧
  (∀ z, ¬ constantU (range 3) Y z)
theorem test_three {m : ℕ} {X Y : Host} (hm : 3 ≤ m) (hx : good (range 3) X m) (hy : good (range 3) Y m) (dx : U (X 0) ≠ U (X 1)) (dy : U (Y 0) ≠ U (Y 1)) (e : Moments (range 3) (range 3) X Y 6) (f : one (range 3) X (term 2 1) ≠ one (range 3) Y (term 2 1)) : witness m X Y := by sorry
theorem first (d : ℕ) : witness (156+3*d) (A d) (B d) := by sorry
theorem second (d : ℕ) : witness (409+3*d) (C d) (D d) := by sorry
theorem third (d : ℕ) : witness (488+3*d) (E d) (F d) := by sorry
theorem all_large (m : ℕ) (hm : 486 ≤ m) : ∃ X Y, witness m X Y := by sorry
theorem two (d : ℕ) : sharp 2 (27+3*d) 6 (G d) (H d) := by sorry
end Ultra
-- Ultra.Results
namespace Ultra
open Finset
variable {m k b : ℕ} {s t : Ids} {X Y : Host}
theorem universal (hb : 1 ≤ b) (hm : 3 ≤ m) : Recovers b m (3*b) := by sorry
theorem two_exact (d : ℕ) : Minimum 2 (27+3*d) 6 := by sorry
theorem three_exact (hm : 486 ≤ m) : (LocalFree 3 m 2 ∧ Minimum 3 m 7) ∨ (¬ LocalFree 3 m 2 ∧ Minimum 3 m 9) := by sorry
theorem padding (n d : ℕ) (hn : 1 ≤ n) : ¬ Recovers (2^n+d) (n+4) n := by sorry
theorem saturation (hn : 5 ≤ m) (hb : 2^(m-4) ≤ b) : Minimum b m (m-3) := by sorry
end Ultra
-- Ultra.Check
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
theorem safe_lookup (T : Tree) (h : sound T = true) (k : ℕ) : safe (lookup T k) = true := by sorry
def cover (m : ℕ) (T : Tree) : Bool :=
  (List.range (m/3+1)).all fun x =>
  (List.range ((m-x)/2+1)).all fun y =>
    if 0 < x ∧ x ≤ y then
      let a : Ball := ⟨x,y,m-x-y⟩
      (lookup T a.u).contains a.v
    else true
theorem covered {m : ℕ} {T : Tree} (h : cover m T = true) {a : Ball} (ha : a.valid m) : a.v ∈ lookup T a.u := by sorry
theorem triple_ok {L : List ℕ} {p : ℕ → ℕ → ℕ → Bool} (h : triples L p = true) {a b c : ℕ} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (ab : a ≤ b) (bc : b ≤ c) : p a b c = true := by sorry
theorem order3 {L : List ℕ} {a b c : ℕ} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) : ∃ i ∈ L, ∃ j ∈ L, ∃ k ∈ L, i ≤ j ∧ j ≤ k ∧ ∀ n : ℕ, (a:ℤ)^n + (b:ℤ)^n + (c:ℤ)^n = (i:ℤ)^n + (j:ℤ)^n + (k:ℤ)^n := by sorry
theorem safe_cube {L : List ℕ} (h : safe L = true) {a b c d e f : ℕ} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hd : d ∈ L) (he : e ∈ L) (hf : f ∈ L) (h1 : (a:ℤ) + b + c = (d:ℤ) + e + f) (h2 : (a:ℤ)^2 + (b:ℤ)^2 + (c:ℤ)^2 = (d:ℤ)^2 + (e:ℤ)^2 + (f:ℤ)^2) : (a:ℤ)^3 + (b:ℤ)^3 + (c:ℤ)^3 = (d:ℤ)^3 + (e:ℤ)^3 + (f:ℤ)^3 := by sorry
theorem checked {m : ℕ} {T : Tree} (hs : sound T = true) (hc : cover m T = true) : LocalFree 3 m 2 := by sorry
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
-- Ultra.Chunk
namespace Ultra.Check
theorem glue {u : ℕ} {vs : List ℕ} {l r : Tree} (a : safe vs = true) (b : sound l = true) (c : sound r = true) : sound (.node u vs l r) = true := by sorry
def row (m : ℕ) (T : Tree) (x : ℕ) :=
  (List.range ((m-x)/2+1)).all fun y =>
    if 0 < x ∧ x ≤ y then
      let a : Ball := ⟨x,y,m-x-y⟩
      (lookup T a.u).contains a.v
    else true
def seg (m : ℕ) (T : Tree) (l r : ℕ) := ∀ x, l ≤ x → x < r → row m T x = true
theorem segment {m : ℕ} {T : Tree} {l r : ℕ} (h : (List.range' l (r-l)).all (row m T) = true) : seg m T l r := by sorry
theorem combine {m : ℕ} {T : Tree} {l d r : ℕ} (a : seg m T l d) (b : seg m T d r) : seg m T l r := by sorry
theorem finish {m : ℕ} {T : Tree} (h : seg m T 0 (m/3+1)) : cover m T = true := by sorry
end Ultra.Check
-- Ultra.Sieve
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
-- Ultra.Sound
namespace Ultra.Sieve
open Check
def Valid (L : Plan) :=
  0 < L.p ∧ ∀ r ∈ L.modes, 0 < r.t ∧ r.t ≤ 2^6
theorem fold_bit {p e n i : ℕ} (_hp : 0 < p) (hi : i < p*2^e) (h : n.testBit i = true) : (fold p n e).testBit (i%p) = true := by sorry
theorem dot_match {a b c : Key} (h : Matches a b c) (f : Map3) : dot f a + dot f b = dot f c := by sorry
theorem code_match {L : Plan} (v : Valid L) {r : Mode} (hr : r ∈ L.modes) {a b c : Key} (h : Matches a b c) : code L r a + code L r b = code L r c ∨ code L r a + code L r b = L.p*r.t + code L r c := by sorry
def Has (L : Plan) (f : Flags) (a : Key) :=
  ∀ r ∈ L.modes, (f r).testBit (code L r a) = true
theorem bit_remains {L : Plan} (v : Valid L) {T : Bag} {past : Flags} {r : Mode} (hr : r ∈ L.modes) {a b c : Key} (h : Matches a b c) (hb : Has L past b) (hc : Has L (flags L · T) c) : (possible L past (total L T) a r).testBit (low L b) = true := by sorry
theorem rejected {L : Plan} (v : Valid L) {T : Bag} {past : Flags} {a b c : Key} (h : Matches a b c) (hb : Has L past b) (hc : Has L (flags L · T) c) (rs : List Mode) (sub : ∀ r ∈ rs, r ∈ L.modes) (n : ℕ) (i : n.testBit (low L b) = true) : reject L past (total L T) a rs n = false := by sorry
theorem marked (L : Plan) (r : Mode) {a : Key} {V : List Key} (ha : a ∈ V) : (mark L r V).testBit (code L r a) = true := by sorry
theorem inside_has (L : Plan) {T : Bag} {a : Key} (ha : Inside a T) : Has L (flags L · T) a := by sorry
theorem run_past {L : Plan} (v : Valid L) {T S : Bag} {past : Flags} (goodRun : run L (total L T) S past = true) {a b c : Key} (ha : Inside a S) (hb : Has L past b) (hc : Inside c T) (h : Matches a b c) : False := by sorry
theorem run_sound {L : Plan} (v : Valid L) {T S : Bag} {past : Flags} (goodRun : run L (total L T) S past = true) {a b c : Key} (ha : Inside a S) (hb : Inside b S) (hc : Inside c T) (h : Matches a b c) : a.u = b.u := by sorry
end Ultra.Sieve
-- Ultra.Bridge
namespace Ultra.Sieve
open Check
theorem fits_lookup {S : Bag} {T : Tree} (h : fits S T = true) (u : ℕ) : (lookup T u).length ≤ 1 ∨ lookup T u = seek u S := by sorry
theorem from_seek {S : Bag} {u x y : ℕ} (hx : x ∈ seek u S) (hy : y ∈ seek u S) (lt : y < x) : Inside (key u x y) S := by sorry
def Entry (m : ℕ) (u x : ℤ) : Prop :=
  ∃ a : Ball, a.valid m ∧ U a = u ∧ V a = x
def NoMix (m : ℕ) := ∀ {u v w a b c d e f : ℤ},
  Entry m u a → Entry m u b → Entry m v c → Entry m v d →
  Entry m w e → Entry m w f → b < a → d < c → f < e →
  a-b+(c-d) = e-f → u*(a-b)+v*(c-d) = w*(e-f) →
  a^2-b^2+(c^2-d^2) = e^2-f^2 → u = v
theorem in_table {m : ℕ} {S : Bag} {T : Tree} (cov : cover m T = true) (ft : fits S T = true) {u a b : ℤ} (ha : Entry m u a) (hb : Entry m u b) (lt : b < a) : ∃ x : Key, Inside x S ∧ (x.u:ℤ) = u ∧ (x.d:ℤ) = a-b ∧ (x.e:ℤ) = a^2-b^2 := by sorry
theorem certificate {m : ℕ} {T : Tree} {S : Bag} {L : Plan} (v : Valid L) (cov : cover m T = true) (ft : fits S T = true) (runOK : run L (total L S) S (fun _ => 0) = true) : NoMix m := by sorry
end Ultra.Sieve
-- Ultra.Move
namespace Ultra
open Finset
def plus (d : ℕ) (a : Ball) : Ball := ⟨a.x+d,a.y+d,a.z+d⟩
theorem move {b m r : ℕ} (d : ℕ) (h : LocalFree b (m+3*d) r) : LocalFree b m r := by sorry
theorem exact_of_local {m : ℕ} {X Y : Host} (hm : 3 ≤ m) (l : LocalFree 3 m 2) (e : witness m X Y) : Minimum 3 m 7 := by sorry
end Ultra
-- Ultra.Mixed
namespace Ultra.Sieve
open Finset
theorem shift_entry {m : ℕ} {u a : ℤ} (d : ℕ) (e : Entry m u a) : Entry (m+3*d) (u+2*d*(m:ℤ)+3*(d:ℤ)^2) (a+d*u+(d:ℤ)^2*m+(d:ℤ)^3) := by sorry
theorem down {m : ℕ} (d : ℕ) (n : NoMix (m+3*d)) : NoMix m := by sorry
theorem mixed_cancel {m : ℕ} (n : NoMix m) {u v w a b c d e f : ℤ} (ha : Entry m u a) (hb : Entry m u b) (hc : Entry m v c) (hd : Entry m v d) (he : Entry m w e) (hf : Entry m w f) (p : a-b + (c-d) + (e-f) = 0) (q : u*(a-b) + v*(c-d) + w*(e-f) = 0) (r : a^2-b^2 + (c^2-d^2) + (e^2-f^2) = 0) : u^2*(a-b) + v^2*(c-d) + w^2*(e-f) = 0 := by sorry
variable {m : ℕ} {s t : Ids} {X Y : Host}
theorem pair_rows (es : s.card = 3) (et : t.card = 3) (h : Moments s t X Y 6) : ∃ a b c d e f, s = {a,b,c} ∧ t = {d,e,f} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f ∧ U (X a) = U (Y d) ∧ U (X b) = U (Y e) ∧ U (X c) = U (Y f) := by sorry
theorem raise_seven (n : NoMix m) (es : s.card = 3) (et : t.card = 3) (hx : good s X m) (hy : good t Y m) (h : Moments s t X Y 6) : Moments s t X Y 7 := by sorry
theorem six_suffices (hm : 3 ≤ m) (n : NoMix m) (l : LocalFree 3 m 2) : Recovers 3 m 6 := by sorry
end Ultra.Sieve
-- Ultra.Six
namespace Ultra
open Finset
def leftSix (t : ℕ) := row3 ⟨1,4,4+t⟩ ⟨2,2,5+t⟩ ⟨3,3,3+t⟩ 0
def rightSix (t : ℕ) := row3 ⟨1,3,5+t⟩ ⟨2,3,4+t⟩ ⟨2,4,3+t⟩ 0
def varying (m k : ℕ) (X Y : Host) :=
  sharp 3 m k X Y ∧ (∀ z, ¬ constantU (range 3) X z) ∧
    (∀ z, ¬ constantU (range 3) Y z)
theorem sharp_six (t : ℕ) : ∃ X Y, varying (9+t) 6 X Y := by sorry
theorem lower_six (t : ℕ) : ¬ Recovers 3 (9+t) 5 := by sorry
theorem six_exact {m : ℕ} (hm : 9 ≤ m) (h : Sieve.NoMix m) (l : LocalFree 3 m 2) : Minimum 3 m 6 := by sorry
end Ultra
-- Ultra.Tiny
namespace Ultra
open Finset
def occ (s : Ids) (X : Host) (a : Ball) : ℤ :=
  (s.filter fun i => X i = a).card
def Small (m k : ℕ) (a b c d e : Ball) :=
  (∀ x : Ball, x.valid m → x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e) ∧
  (∀ x : Ball, x.valid m → ∀ f : FunB,
    f x = (if x=a then f a else 0) + (if x=b then f b else 0) +
    (if x=c then f c else 0) + (if x=d then f d else 0) + (if x=e then f e else 0)) ∧
  ∀ A B C D E : ℤ,
    -3 ≤ A → A ≤ 3 → -3 ≤ B → B ≤ 3 → -3 ≤ C → C ≤ 3 →
    -3 ≤ D → D ≤ 3 → -3 ≤ E → E ≤ 3 →
    (∀ i j, 2*i+3*j ≤ k →
      A * term i j a + B * term i j b + C * term i j c + D * term i j d + E * term i j e = 0) →
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0
theorem tiny_rec {m k : ℕ} {a b c d e : Ball} (sm : Small m k a b c d e) (hn : k ≤ 3*m) : Recovers 3 m k := by sorry
theorem size_seven : Recovers 3 7 3 := by sorry
theorem size_eight : Recovers 3 8 4 := by sorry
theorem fail_small {m k : ℕ} {X Y : Host} (hx : good (range 3) X m) (hy : good (range 3) Y m) (eq : Moments (range 3) (range 3) X Y k) (i j : ℕ) (ne : one (range 3) X (term i j) ≠ one (range 3) Y (term i j)) : ¬ Recovers 3 m k := by sorry
theorem from_cap {m k : ℕ} (hm : m ≤ k+3) (hn : k ≤ 3*m) : Recovers 3 m k := by sorry
theorem tiny_one {m : ℕ} (hm : 3 ≤ m) (hu : m ≤ 4) : Minimum 3 m 1 := by sorry
theorem tiny5 : Minimum 3 5 2 := by sorry
theorem tiny6 : Minimum 3 6 3 := by sorry
theorem tiny7 : Minimum 3 7 3 := by sorry
theorem tiny8 : Minimum 3 8 4 := by sorry
end Ultra
-- Ultra.Scale
namespace Ultra
open Finset
def dilate (n : ℕ) (a : Ball) : Ball := ⟨n*a.x,n*a.y,n*a.z⟩
theorem unscale {m n b j : ℕ} (hn : 0 < n) (l : LocalFree b (n*m) j) : LocalFree b m j := by sorry
def Nine (m : ℕ) := ¬ LocalFree 3 m 2
theorem propagate {m : ℕ} (h : Nine m) (n d : ℕ) (hn : 0 < n) : Nine (n*m+3*d) := by sorry
theorem spread {m : ℕ} (h : Nine m) (hm : m%3 ≠ 0) {a : ℕ} (ha : 3*m ≤ a) : Nine a := by sorry
end Ultra
-- Ultra.Counting
namespace Ultra.Cards
open Finset
variable {α β : Type}
def scan (choices : ℕ → Finset α) (tag : α → β) :
    List ℕ → (Multiset β → ℤ) → ℤ
  | [], F => F 0
  | i :: l, F => ∑ x ∈ choices i, scan choices tag l (fun D => F (tag x ::ₘ D))
noncomputable def enumerate (choices : ℕ → Finset α) (tag : α → β)
    (s : Ids) (F : Multiset β → ℤ) := scan choices tag s.toList F
variable (C : ℕ → Finset α) (T : α → β)
theorem scan_perm {l r : List ℕ} (h : l.Perm r) (F : Multiset β → ℤ) : scan C T l F = scan C T r F := by sorry
theorem enumerated {i : ℕ} {s : Ids} (hi : i ∉ s) (F : Multiset β → ℤ) : enumerate C T (insert i s) F = ∑ x ∈ C i, enumerate C T s (fun D => F (T x ::ₘ D)) := by sorry
theorem add_test (s : Ids) (F G : Multiset β → ℤ) : enumerate C T s (fun D => F D + G D) = enumerate C T s F + enumerate C T s G := by sorry
theorem scale_test (s : Ids) (c : ℤ) (F : Multiset β → ℤ) : enumerate C T s (fun D => c * F D) = c * enumerate C T s F := by sorry
variable [DecidableEq β]
def num (i : ℕ) (a : β) : ℤ := ∑ x ∈ C i, if a = T x then 1 else 0
theorem point (s : Ids) (a : β) (F : Multiset β → ℤ) : enumerate C T s (fun D => (D.count a : ℤ) * F D) = ∑ i ∈ s, num C T i a * enumerate C T (s.erase i) (fun D => F (a ::ₘ D)) := by sorry
noncomputable def freq (s : Ids) (D : Multiset β) : ℤ :=
  enumerate C T s (fun E => if E = D then 1 else 0)
theorem freq_step (s : Ids) (a : β) (D : Multiset β) : (((D.count a:ℤ)+1) * freq C T s (a ::ₘ D)) = ∑ i ∈ s, num C T i a * freq C T (s.erase i) D := by sorry
def adjust (tag : α → β) (w : α → ℤ) : List α → ℤ
  | [] => 1
  | p :: l => w p * ((((l.map tag : List β) : Multiset β).count (tag p) : ℤ)+1) *
      adjust tag w l
theorem adjust_pos (w : α → ℤ) (hw : ∀ p, 0 < w p) (l : List α) : 0 < adjust T w l := by sorry
theorem convert_count {γ δ : Type} (X : ℕ → γ) (slot : δ → Test γ) (code : δ → β) (w : δ → ℤ) (rel : ∀ i a, (slot a).f (X i) = w a * num C T i (code a)) (s : Ids) (l : List δ) (hn : s.card = l.length) : inj X s (l.map slot) = adjust code w l * freq C T s (l.map code) := by sorry
end Ultra.Cards
-- Ultra.Subset
namespace Ultra.Cards
open Finset
abbrev Draw := Ids × Ids × Ids
def cells (a : Ball) (i : ℕ) := if i = 0 then a.x else if i = 1 then a.y else a.z
def triple (p : Ball) : List ℕ := [p.x,p.y,p.z]
def profile (p : Ball) : Multiset ℕ := triple p
def drawn (x : Draw) : Multiset ℕ := [x.1.card,x.2.1.card,x.2.2.card]
def pick (n : ℕ) := (range n).powerset
def selection (a : Ball) : Finset Draw := pick a.x ×ˢ pick a.y ×ˢ pick a.z
def orderCell (n : ℕ) : Test ℕ := ⟨n,fun v => fall n v⟩
def fac (n : ℕ) : ℤ := n.factorial
def rowFactor (p : Ball) : ℤ := adjust id fac (triple p)
theorem cell_count (Z : ℕ → ℕ) (i p : ℕ) : (orderCell p).f (Z i) = fac p * num (pick ∘ Z) card i p := by sorry
theorem row_count (p a : Ball) : inj (cells a) {0,1,2} ((triple p).map orderCell) = (slot p).f a := by sorry
theorem three_freq (a p : Ball) : freq (pick ∘ cells a) card {0,1,2} (List.map id (triple p)) = (∑ x ∈ selection a, if profile p = drawn x then 1 else 0 : ℤ) := by sorry
theorem row_choose (X : Host) (i : ℕ) (p : Ball) : (slot p).f (X i) = rowFactor p * num (selection ∘ X) drawn i (profile p) := by sorry
theorem row_pos (p : Ball) : 0 < rowFactor p := by sorry
noncomputable def frequency (s : Ids) (X : Host) (l : List Ball) :=
  freq (selection ∘ X) drawn s (l.map profile)
theorem double_count (s : Ids) (X : Host) (l : List Ball) (h : s.card = l.length) : count s X l = adjust profile rowFactor l * frequency s X l := by sorry
def emptySlots : Ball := ⟨0,0,0⟩
theorem pad (s : Ids) (X : Host) (l : List Ball) : count s X (l ++ [emptySlots]) = 6 * ((s.card:ℤ) - l.length) * count s X l := by sorry
theorem overflow (s : Ids) (X : Host) (l : List Ball) (h : s.card < l.length) : count s X l = 0 := by sorry
def Subsets (s t : Ids) (X Y : Host) (k : ℕ) :=
  ∀ l : List Ball, l.length = s.card → cost l = k → frequency s X l = frequency t Y l
theorem subsets_iff {s t : Ids} {X Y : Host} {k : ℕ} (he : s.card = t.card) : Subsets s t X Y k ↔ Deck s t X Y k := by sorry
theorem subset_moments {s t : Ids} {X Y : Host} {m k : ℕ} (hx : good s X m) (hy : good t Y m) (he : s.card = t.card) (hk : k ≤ s.card*m) : Subsets s t X Y k ↔ Moments s t X Y k := by sorry
theorem subsets_recover (b m k : ℕ) : Recovers b m k ↔ ∀ {s t : Ids} {X Y : Host}, s.card = b → t.card = b → good s X m → good t Y m → Subsets s t X Y k → Iso s t X Y := by sorry
end Ultra.Cards
-- Ultra.Converse
namespace Ultra.Sieve
open Finset
variable {m : ℕ}
theorem realize {u v w a b c d e f : ℤ} (hm : 3 ≤ m) (ha : Entry m u a) (hb : Entry m u b) (hc : Entry m v c) (hd : Entry m v d) (he : Entry m w e) (hf : Entry m w f) (ab : b < a) (cd : d < c) (p : a-b + (c-d) = e-f) (q : u*(a-b) + v*(c-d) = w*(e-f)) (r : a^2-b^2 + (c^2-d^2) = e^2-f^2) (ne : u ≠ v) : ∃ X Y, witness m X Y := by sorry
theorem mixed_iff (hm : 3 ≤ m) : (∃ X Y, sharp 3 m 7 X Y) ↔ ¬ NoMix m := by sorry
theorem persistent {d : ℕ} (hm : 3 ≤ m) (h : ∃ X Y, sharp 3 m 7 X Y) : ∃ X Y, sharp 3 (m+3*d) 7 X Y := by sorry
end Ultra.Sieve
-- Ultra.Minimum
namespace Ultra
open Finset Cards
def Distinguishes (b m k : ℕ) :=
  ∀ {s t : Ids} {X Y : Host}, s.card = b → t.card = b → good s X m → good t Y m →
  Subsets s t X Y k → ∀ a : Ball,
    (s.filter fun i => X i = a).card = (t.filter fun i => Y i = a).card
def MinimumSubsets (b m k : ℕ) := 0 < k ∧ k ≤ b*m ∧ Distinguishes b m k ∧
  ∀ j, 0 < j → j < k → ¬ Distinguishes b m j
def Varies (s : Ids) (X : Host) := ∀ z, ¬ constantU s X z
def OnVarying (m k : ℕ) :=
  ∀ {s t : Ids} {X Y : Host}, s.card = 3 → t.card = 3 → good s X m → good t Y m →
  Varies s X → Varies t Y → Subsets s t X Y k → Iso s t X Y
def MinimumVarying (m k : ℕ) :=
  0 < k ∧ k ≤ 3*m ∧ OnVarying m k ∧ ∀ j, 0 < j → j < k → ¬ OnVarying m j
theorem distinguishes_iff (b m k : ℕ) : Distinguishes b m k ↔ Recovers b m k := by sorry
theorem minimum_iff (b m k : ℕ) : MinimumSubsets b m k ↔ Minimum b m k := by sorry
theorem varying_bound {m k : ℕ} (hk : 1 ≤ k) (hn : k ≤ 3*m) (h : ∃ X Y, varying m k X Y) (recov : OnVarying m k) : MinimumVarying m k := by sorry
theorem varying_upper {m : ℕ} (hm : 3 ≤ m) : OnVarying m 7 := by sorry
theorem no_two_minima {b m k j : ℕ} (f : Minimum b m k) (g : Minimum b m j) : k = j := by sorry
end Ultra
-- Ultra.Enumeration
namespace Ultra
open Finset
variable {b m k r : ℕ}
theorem upper_test (h : MinimumSubsets b m r) (hk : 2*b+1 ≤ k) (hn : k ≤ b*m) : r ≤ k ↔ LocalFree b m (k/3) := by sorry
theorem divisible (h : MinimumSubsets b m r) (hr : 2*b+1 < r) : 3 ∣ r := by sorry
theorem extreme (hb : 2 ≤ b) (hm : 3 ≤ m) : MinimumSubsets b m (3*b) ↔ ¬ LocalFree b m (b-1) := by sorry
theorem fixed_size (hb : 2 ≤ b) (hm : 3 ≤ m) : Distinguishes b m (max 1 (m-3)) ∧ (m ≤ 4 → MinimumSubsets b m 1) ∧ (5 ≤ m → 2^(m-4) ≤ b → MinimumSubsets b m (m-3)) := by sorry
theorem two_subsets (d : ℕ) : MinimumSubsets 2 (27+3*d) 6 := by sorry
def rowSet (m : ℕ) : Finset Ball :=
  ((range (m+1) ×ˢ range (m+1)).filter (fun a =>
    0 < a.1 ∧ a.1 ≤ a.2 ∧ a.1 + 2*a.2 ≤ m)).image fun a => ⟨a.1,a.2,m-a.1-a.2⟩
theorem legal (a : Ball) : a ∈ rowSet m ↔ a.valid m := by sorry
abbrev Catalogue (b m : ℕ) := Sym ↥(rowSet m) b
def entries (w : Catalogue b m) := w.val.map Subtype.val
def vector (k : ℕ) (w : Catalogue b m) (i j : ℕ) :=
  if 2*i+3*j ≤ k then ((entries w).map (term i j)).sum else 0
noncomputable def distinctVectors (b m k : ℕ) : ℕ := by
  classical
  exact (univ.image (vector (b:=b) (m:=m) k)).card
def encodeRows {s : Ids} {X : Host} (hs : s.card = b) (hx : good s X m) :
    Catalogue b m :=
  Sym.mk (s.val.attach.map (fun i => (⟨X i.val,(legal _).mpr (hx _ i.property)⟩ : ↥(rowSet m))))
    (by rw [Multiset.card_map,← Finset.attach_val]; change s.attach.card = _; rwa [card_attach])
theorem entries_encode {s : Ids} {X : Host} (hs : s.card = b) (hx : good s X m) : entries (encodeRows hs hx) = s.val.map X := by sorry
theorem listRows (w : Catalogue b m) : ∃ X : Host, good (range b) X m ∧ entries w = (range b).val.map X := by sorry
theorem entries_eq {s t : Ids} {X Y : Host} (hx : good s X m) (hy : good t Y m) : s.val.map X = t.val.map Y ↔ Iso s t X Y := by sorry
theorem vector_eq {s t : Ids} {X Y : Host} {w z : Catalogue b m} (e : entries w = s.val.map X) (f : entries z = t.val.map Y) : vector k w = vector k z ↔ Moments s t X Y k := by sorry
theorem enumeration (hn : k ≤ b*m) : distinctVectors b m k = Nat.choose ((rowSet m).card+b-1) b ↔ Recovers b m k := by sorry
theorem algorithm (hb : 2 ≤ b) (hm : 3 ≤ m) : ∃ r, MinimumSubsets b m r ∧ r ≤ min (3*b) (max 1 (m-3)) ∧ IsLeast {k | 0 < k ∧ distinctVectors b m k = Nat.choose ((rowSet m).card+b-1) b} r := by sorry
theorem smallCounts : (rowSet 3).card = 1 ∧ (rowSet 4).card = 1 ∧ (rowSet 5).card = 2 ∧ (rowSet 6).card = 3 ∧ (rowSet 7).card = 4 ∧ (rowSet 8).card = 5 ∧ distinctVectors 3 5 2 = 4 ∧ distinctVectors 3 6 3 = 10 ∧ distinctVectors 3 7 3 = 20 ∧ distinctVectors 3 8 4 = 35 := by sorry
end Ultra
-- Ultra.Numbers
namespace Ultra
open Finset Cards
theorem cubic (a : Ball) (x : ℤ) : x^3-a.size*x^2+U a*x-V a = (x-a.x)*(x-a.y)*(x-a.z) := by sorry
theorem translate (a : Ball) (d : ℕ) : (plus d a).size = a.size + 3*d ∧ U (plus d a) = U a + 2*a.size*d + 3*(d:ℤ)^2 ∧ V (plus d a) = V a + d*U a + a.size*(d:ℤ)^2 + (d:ℤ)^3 := by sorry
def reflect (n : ℕ) (a : Ball) : Ball := ⟨n-a.z,n-a.y,n-a.x⟩
theorem reflection {a : Ball} {m n : ℕ} (h : a.valid m) (z : a.z < n) : (reflect n a).valid (3*n-m) ∧ U (reflect n a) = U a - 2*(n:ℤ)*m + 3*(n:ℤ)^2 ∧ V (reflect n a) = -V a + (n:ℤ)*U a - (n:ℤ)^2*m + (n:ℤ)^3 := by sorry
theorem changeKey (m d q x y : ℤ) :
    let s := d*q+m*d^2+d^3
    let r := 2*m*d+3*d^2
    ((x+s)-(y+s),(q+r)*((x+s)-(y+s)),(x+s)^2-(y+s)^2) =
    (x-y,q*(x-y)+r*(x-y),x^2-y^2+2*d*(q*(x-y))+2*(m*d^2+d^3)*(x-y)) := by sorry
theorem rawSix (t : ℕ) : one (range 3) (leftSix t) (term 0 2) - one (range 3) (rightSix t) (term 0 2) = 4*((t:ℤ)+1)*(t+2) ∧ 0 < 4*((t:ℤ)+1)*(t+2) ∧ U (leftSix t 2) - U (leftSix t 0) = t+3 ∧ U (rightSix t 1) - U (rightSix t 0) = t+3 := by sorry
def pairData (X Y : Host) (i : ℕ) :=
  (U (X i), U (Y i), V (X i)-V (Y i))
theorem seedData : (List.range 3).map (pairData (A 0) (B 0)) = [(6005,6005,-50388),(6173,6173,56100),(7655,7655,-5712)] ∧ (List.range 3).map (pairData (C 0) (D 0)) = [(35918,35918,-171360),(38388,38388,291060),(41924,41924,-119700)] ∧ (List.range 3).map (reflect 299 ∘ C 0) = (List.range 3).map (E 0) ∧ (List.range 3).map (reflect 299 ∘ D 0) = (List.range 3).map (F 0) ∧ (List.range 2).map (fun i => (U (G 0 i),V (G 0 i),U (H 0 i),V (H 0 i))) = [(194,288,194,168),(194,288,194,408)] := by sorry
def sevenCard : List Ball := [⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,1⟩]
def singleSum (X : Host) := V (X 0)*U (X 1)*U (X 2) +
    V (X 1)*U (X 0)*U (X 2) + V (X 2)*U (X 0)*U (X 1)
theorem sevenCount : cost sevenCard = 7 ∧ frequency (range 3) (A 0) sevenCard = 7619871619620 ∧ frequency (range 3) (B 0) sevenCard = 7633839173220 ∧ singleSum (A 0) = 7619871619620 ∧ singleSum (B 0) = 7633839173220 := by sorry
theorem opening : ¬ Iso (range 3) (range 3) (A 0) (B 0) ∧ Subsets (range 3) (range 3) (A 0) (B 0) 6 ∧ ¬ Subsets (range 3) (range 3) (A 0) (B 0) 7 ∧ Subsets (range 3) (range 3) (A 1) (B 1) 6 := by sorry
theorem example5 : Moments (range 3) (range 3) (row3 ⟨1,1,3⟩ ⟨1,1,3⟩ ⟨1,2,2⟩ 0) (row3 ⟨1,1,3⟩ ⟨1,1,3⟩ ⟨1,1,3⟩ 0) 1 ∧ one (range 3) (row3 ⟨1,1,3⟩ ⟨1,1,3⟩ ⟨1,2,2⟩ 0) (term 1 0) ≠ one (range 3) (row3 ⟨1,1,3⟩ ⟨1,1,3⟩ ⟨1,1,3⟩ 0) (term 1 0) := by sorry
theorem example6 : Moments (range 3) (range 3) (row3 ⟨1,2,3⟩ ⟨1,2,3⟩ ⟨1,2,3⟩ 0) (row3 ⟨1,1,4⟩ ⟨2,2,2⟩ ⟨2,2,2⟩ 0) 2 ∧ one (range 3) (row3 ⟨1,2,3⟩ ⟨1,2,3⟩ ⟨1,2,3⟩ 0) (term 0 1) ≠ one (range 3) (row3 ⟨1,1,4⟩ ⟨2,2,2⟩ ⟨2,2,2⟩ 0) (term 0 1) := by sorry
theorem example7 : Moments (range 3) (range 3) (row3 ⟨1,1,5⟩ ⟨1,3,3⟩ ⟨1,3,3⟩ 0) (row3 ⟨1,1,5⟩ ⟨1,2,4⟩ ⟨2,2,3⟩ 0) 2 ∧ one (range 3) (row3 ⟨1,1,5⟩ ⟨1,3,3⟩ ⟨1,3,3⟩ 0) (term 0 1) ≠ one (range 3) (row3 ⟨1,1,5⟩ ⟨1,2,4⟩ ⟨2,2,3⟩ 0) (term 0 1) := by sorry
theorem example8 : Moments (range 3) (range 3) (row3 ⟨1,2,5⟩ ⟨1,2,5⟩ ⟨1,2,5⟩ 0) (row3 ⟨1,1,6⟩ ⟨1,3,4⟩ ⟨1,3,4⟩ 0) 3 ∧ one (range 3) (row3 ⟨1,2,5⟩ ⟨1,2,5⟩ ⟨1,2,5⟩ 0) (term 2 0) ≠ one (range 3) (row3 ⟨1,1,6⟩ ⟨1,3,4⟩ ⟨1,3,4⟩ 0) (term 2 0) := by sorry
end Ultra
-- Ultra.Endpoints
namespace Ultra
open Finset Sieve
theorem noCommon {s t : Ids} {X Y : Host} (e : s.card = t.card) (h : Critical s t X Y) {i j : ℕ} (hi : i ∈ s) (hj : j ∈ t) : V (X i) ≠ V (Y j) := by sorry
theorem keyUnique {a b c d q u : ℤ} (x : b < a) (p : a-b = c-d) (h : q*(a-b) = u*(c-d)) (e : a^2-b^2 = c^2-d^2) : q = u ∧ a = c ∧ b = d := by sorry
theorem chain {m : ℕ} {u a b c d e f : ℤ} (l : LocalFree 3 m 2) (ha : Entry m u a) (hb : Entry m u b) (hc : Entry m u c) (hd : Entry m u d) (he : Entry m u e) (hf : Entry m u f) (ab : b < a) (cd : d < c) (p : a-b+(c-d) = e-f) (r : a^2-b^2+(c^2-d^2) = e^2-f^2) : (a=e ∧ b=c ∧ d=f) ∨ (c=e ∧ d=a ∧ b=f) := by sorry
end Ultra
-- Ultra.Exact
namespace Ultra
open Finset
theorem leastChanged {s t : Ids} {X Y : Host} {m k : ℕ} (hx : good s X m) (hy : good t Y m) (he : s.card = t.card) (hk : 2*s.card ≤ k) (hn : k ≤ s.card*m) (h : Cards.Subsets s t X Y k) {z : ℤ} (hz : z ∈ changed s t X Y) (least : ∀ q ∈ changed s t X Y, (fibre s X z).card ≤ (fibre s X q).card) : (∀ q, (fibre s X q).card = (fibre t Y q).card) ∧ (changed s t X Y).card * (fibre s X z).card ≤ s.card ∧ k + 2 < 2*(changed s t X Y).card + 3*(fibre s X z).card := by sorry
theorem affineMoments {s t : Ids} {X Y : Host} {k : ℕ} (h : Moments s t X Y k) (a b c d : ℤ) (i j : ℕ) (w : 2*i+3*j ≤ k) : one s X (fun x => (U x+a)^i*(b*V x+c*U x+d)^j) = one t Y (fun x => (U x+a)^i*(b*V x+c*U x+d)^j) := by sorry
theorem newWeight (i j : ℕ) : 2*i+3*j = 7 ↔ i = 2 ∧ j = 1 := by sorry
theorem internalNode {u v w a b : ℤ} (ha : 0 < a) (hb : 0 < b) (lt : u < v) (h : u*a+v*b=w*(a+b)) : u < w ∧ w < v := by sorry
theorem endpointRanges (m : ℕ) (h : 9 ≤ m) (hi : m ≤ 512) : ((m%3 = 0 → ((m < 156 ↔ 9 ≤ m ∧ m ≤ 153) ∧ (156 ≤ m ↔ 156 ≤ m ∧ m ≤ 510))) ∧ (m%3 = 1 → ((m < 409 ↔ 10 ≤ m ∧ m ≤ 406) ∧ (409 ≤ m ↔ 409 ≤ m ∧ m ≤ 511))) ∧ (m%3 = 2 → ((m < 488 ↔ 11 ≤ m ∧ m ≤ 485) ∧ (488 ≤ m ↔ 488 ≤ m ∧ m ≤ 512)))) := by sorry
end Ultra
-- Ultra.Geometry
namespace Ultra.Geo
open Finset
variable {I J : Type} [Fintype I] [Fintype J]
def bag {T : Type} (f : I → T) := (univ : Finset I).val.map f
theorem matching {T : Type} (f g : I → T) : bag f = bag g ↔ ∃ e : I ≃ I, ∀ i, g (e i) = f i := by sorry
theorem align {A B : I → Type} (e : (Σ i, A i) ≃ (Σ i, B i)) (h : ∀ x y, (e x).1 = (e y).1 ↔ x.1 = y.1) : ∃ p : I ≃ I, ∀ x, (e x).1 = p x.1 := by sorry
noncomputable def piece {A : I → Type} (i : I) :
    A i ≃ {x : Σ j, A j // x.1 = i} where
  toFun x := ⟨⟨i,x⟩,rfl⟩
  invFun x := x.property ▸ x.val.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨j,x⟩,rfl⟩; rfl
omit [Fintype I] in
theorem restrictPiece {A B : I → Type} (e : (Σ i, A i) ≃ (Σ i, B i)) (p : I ≃ I) (h : ∀ x, (e x).1 = p x.1) (i : I) : ∃ f : A i ≃ B (p i), ∀ x, e ⟨i,x⟩ = ⟨p i,f x⟩ := by sorry
abbrev Points (n : I → J → ℕ) := Σ i, Σ j, Fin (n i j)
noncomputable def distance {n : I → J → ℕ} (x y : Points n) : ℕ := by
  classical
  exact if x = y then 0 else if x.1 ≠ y.1 then 3 else if x.2.1 ≠ y.2.1 then 2 else 1
variable {n m : I → J → ℕ}
omit [Fintype I] [Fintype J] in
theorem levels (x y : Points n) : (distance x y = 0 ↔ x = y) ∧ (distance x y ≤ 2 ↔ x.1 = y.1) ∧ (distance x y ≤ 1 ↔ x.1 = y.1 ∧ x.2.1 = y.2.1) ∧ distance x y ≤ 3 := by sorry
omit [Fintype I] [Fintype J] in
theorem metric (x y z : Points n) : distance x y = distance y x ∧ distance x z ≤ max (distance x y) (distance y z) := by sorry
def code (n : I → J → ℕ) := bag fun i => bag (n i)
theorem isometry : code n = code m ↔ ∃ e : Points n ≃ Points m, ∀ x y, distance (e x) (e y) = distance x y := by sorry
theorem denominator (b m k : ℕ) (h : k ≤ b*m) : ((range (b*m)).powersetCard k).card = Nat.choose (b*m) k ∧ 0 < Nat.choose (b*m) k := by sorry
end Ultra.Geo
-- Ultra.B153
namespace Ultra.Sieve
open Check
theorem boundary153 : NoMix 153 := by sorry
end Ultra.Sieve
-- Ultra.Table510
namespace Ultra.Check
theorem local510 : LocalFree 3 510 2 := by sorry
end Ultra.Check
-- Ultra.Table511
namespace Ultra.Check
theorem local511 : LocalFree 3 511 2 := by sorry
end Ultra.Check
-- Ultra.Table512
namespace Ultra.Check
theorem local512 : LocalFree 3 512 2 := by sorry
end Ultra.Check
-- Ultra.B406
namespace Ultra.Sieve
open Check
theorem boundary406 : NoMix 406 := by sorry
end Ultra.Sieve
-- Ultra.B485
namespace Ultra.Sieve
open Check
theorem boundary485 : NoMix 485 := by sorry
end Ultra.Sieve
-- Ultra.Workload
namespace Ultra.Check
open Ultra.Sieve
def work (g : Bag) :=
  let v := sizes g
  (v.1,v.1*(v.1-1)/2,v.2)
def mixedData (m : ℕ) (v : ℕ × ℕ × ℕ) :=
  ∃ (T : Tree) (S : Bag) (L : Plan), work S = v ∧ cover m T = true ∧
    fits S T = true ∧ Valid L ∧ run L (total L S) S (fun _ => 0) = true
def localData (m : ℕ) (v : ℕ × ℕ × ℕ × ℕ) :=
  ∃ T : Tree, volume T = v ∧ cover m T = true ∧ sound T = true
theorem mixedTables : mixedData 153 (1230,755835,575) ∧ mixedData 406 (4466,9970345,1282) ∧ mixedData 485 (6725,22609450,2124) := by sorry
theorem localTables : localData 510 (21675,10959,12,74891) ∧ localData 511 (21760,15950,8,39368) ∧ localData 512 (21845,16004,8,39583) := by sorry
end Ultra.Check
-- Ultra.Border
namespace Ultra.Border
open Finset
abbrev Fn := ℤ → ℤ
def evalSum (D : Finset ℤ) (f : Fn) (i : ℕ) := ∑ z ∈ D, z^i*f z
def Low (D : Finset ℤ) (f : Fn) (d : ℕ) :=
  ∀ i, i+d+1 < D.card → evalSum D f i = 0
variable {D : Finset ℤ} {δ f g : Fn} {d e : ℕ}
theorem linear (D : Finset ℤ) (δ f g : Fn) (a b : ℤ) (i : ℕ) : evalSum D (fun z => δ z * (a*f z - b*g z)) i = a * evalSum D (fun z => δ z*f z) i - b * evalSum D (fun z => δ z*g z) i := by sorry
theorem shift_index (D : Finset ℤ) (f : Fn) (i k : ℕ) : evalSum D (fun z => f z*z^k) i = evalSum D f (i+k) := by sorry
theorem last_ne (v : ∀ z ∈ D, δ z ≠ 0) (h : Low D δ 0) (p : 0 < D.card) : evalSum D δ (D.card-1) ≠ 0 := by sorry
theorem product (v : ∀ z ∈ D, δ z ≠ 0) (h : Low D δ 0) (hf : Low D (fun z => δ z * f z) d) (hg : Low D (fun z => δ z * g z) e) : Low D (fun z => δ z * (f z * g z)) (d+e) := by sorry
def part (X Y : Fn) (z : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => X z + Y z
  | n+2 => (X z + Y z)*part X Y z (n+1) - (X z * Y z)*part X Y z n
theorem diff (X Y : Fn) (z : ℤ) (n : ℕ) : (X z - Y z)*part X Y z n = X z^(n+1)-Y z^(n+1) := by sorry
def layer (D : Finset ℤ) (X Y : Fn) (j : ℕ) :=
  ∀ i, 2*i+3*j ≤ 2*D.card → evalSum D (fun z => X z^j-Y z^j) i = 0
theorem split_layer (D : Finset ℤ) (X Y : Fn) (n : ℕ) : layer D X Y (n+1) ↔ Low D (fun z => (X z-Y z)*part X Y z n) (3*n/2) := by sorry
theorem three_layers {X Y : Fn} (v : ∀ z ∈ D, X z ≠ Y z) (l1 : layer D X Y 1) (l2 : layer D X Y 2) (l3 : layer D X Y 3) : ∀ j, layer D X Y j := by sorry
end Ultra.Border
-- Ultra.Boundary
namespace Ultra.Border
open Finset
variable {s t : Ids} {X Y : Host}
theorem many_changes (he : s.card = t.card) (e : Moments s t X Y (2*s.card)) (many : 2 ≤ (changed s t X Y).card) : (changed s t X Y).card = s.card := by sorry
theorem singletons (sizes : ∀ z, (fibre s X z).card = (fibre t Y z).card) (h : (changed s t X Y).card = s.card) {z : ℤ} (hz : z ∈ changed s t X Y) : (fibre s X z).card = 1 ∧ (fibre t Y z).card = 1 := by sorry
def value (s : Ids) (X : Host) (z : ℤ) := localSum s X z 1
theorem single_value {z : ℤ} (a : (fibre s X z).card = 1) (j : ℕ) : localSum s X z j = value s X z ^ j := by sorry
theorem changes_ne (sizes : ∀ z, (fibre s X z).card = (fibre t Y z).card) (h : (changed s t X Y).card = s.card) {z : ℤ} (hz : z ∈ changed s t X Y) : value s X z ≠ value t Y z := by sorry
theorem difference (sizes : ∀ z, (fibre s X z).card = (fibre t Y z).card) (h : (changed s t X Y).card = s.card) (i j : ℕ) : one s X (term i j) - one t Y (term i j) = evalSum (changed s t X Y) (fun z => value s X z ^ j - value t Y z ^ j) i := by sorry
def MixedCase (s t : Ids) (X Y : Host) :=
  (∀ z, (fibre s X z).card = (fibre t Y z).card) ∧
  (changed s t X Y).card = s.card ∧
  ∀ i j, 1 ≤ j → j ≤ 3 → 2*i+3*j ≤ 2*s.card →
    one s X (term i j) = one t Y (term i j)
theorem boundary {m : ℕ} (hx : good s X m) (hy : good t Y m) (he : s.card = t.card) (hm : 3 ≤ m) : Cards.Subsets s t X Y (2*s.card) ↔ (∀ z j, 3*j ≤ 2*s.card → localSum s X z j = localSum t Y z j) ∨ MixedCase s t X Y := by sorry
end Ultra.Border
-- Ultra
namespace Ultra
open Check
theorem local_range {m : ℕ} (hm : m ≤ 512) : LocalFree 3 m 2 := by sorry
theorem exact_range {m : ℕ} (hm : m ≤ 512) (lo : (m%3 = 0 ∧ 156 ≤ m) ∨ (m%3 = 1 ∧ 409 ≤ m) ∨ (m%3 = 2 ∧ 488 ≤ m)) : Minimum 3 m 7 := by sorry
def start (m : ℕ) := if m%3 = 0 then 156 else if m%3 = 1 then 409 else 488
theorem before {m : ℕ} (hm : 9 ≤ m) (lt : m < start m) : Minimum 3 m 6 := by sorry
theorem after {m : ℕ} (h : start m ≤ m) : (LocalFree 3 m 2 ∧ Minimum 3 m 7) ∨ (Nine m ∧ Minimum 3 m 9) := by sorry
def threshold (m : ℕ) :=
  if m ≤ 4 then 1 else if m = 5 then 2 else if m ≤ 7 then 3 else if m = 8 then 4
  else if m < start m then 6 else 7
theorem classification {m : ℕ} (hm : 3 ≤ m) (hi : m ≤ 512) : Minimum 3 m (threshold m) := by sorry
theorem nine_iff {m : ℕ} (hm : 3 ≤ m) : Minimum 3 m 9 ↔ Nine m := by sorry
theorem eventual : (∀ m : ℕ, 486 ≤ m → Minimum 3 m 7) ∨ (∃ M : ℕ, ∀ m : ℕ, M ≤ m → ((m%3 = 0 → Minimum 3 m 9) ∧ (m%3 ≠ 0 → Minimum 3 m 7))) ∨ (∃ M : ℕ, ∀ m : ℕ, M ≤ m → Minimum 3 m 9) := by sorry
theorem varying_threshold {m : ℕ} (hm : 9 ≤ m) : MinimumVarying m (if m < start m then 6 else 7) := by sorry
theorem six_iff {m : ℕ} (hm : 3 ≤ m) : MinimumSubsets 3 m 6 ↔ 9 ≤ m ∧ m < start m := by sorry
theorem all_small {m : ℕ} (hm : 3 ≤ m) (hi : m ≤ 512) : MinimumSubsets 3 m (threshold m) := by sorry
theorem all_large_cases {m : ℕ} (h : start m ≤ m) : (LocalFree 3 m 2 ∧ MinimumSubsets 3 m 7) ∨ (Nine m ∧ MinimumSubsets 3 m 9) := by sorry
theorem nonmonotone : MinimumSubsets 3 156 7 ∧ MinimumSubsets 3 157 6 := by sorry
theorem never_five_eight {m : ℕ} (hm : 3 ≤ m) : ¬ MinimumSubsets 3 m 5 ∧ ¬ MinimumSubsets 3 m 8 := by sorry
end Ultra
