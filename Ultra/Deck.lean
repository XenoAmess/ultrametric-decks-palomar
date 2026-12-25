module

public import Ultra.Basis

@[expose] public section
namespace Ultra
open Finset

/-- An ordered list of ordered slot sizes, including zero padding. -/
def slot (p : Ball) : Test Ball := ⟨p.size, sym (fall p.x) (fall p.y) (fall p.z)⟩
def cost (l : List Ball) := wt (l.map slot)
def count (s : Ids) (X : Host) (l : List Ball) := inj X s (l.map slot)

/-- Ordered injective counts at exactly k. Empty rows give redundant tests. -/
def Deck (s t : Ids) (X Y : Host) (k : ℕ) :=
  ∀ l, cost l = k → count s X l = count t Y l

variable {s t : Ids} {X Y : Host} {k m : ℕ}

@[simp] theorem cost_cons (p : Ball) (l) : cost (p :: l) = p.size + cost l := by
  simp [cost,slot]

theorem count_cons (s : Ids) (X : Host) (p : Ball) (l) :
    count s X (p :: l) = ∑ i ∈ s, (slot p).f (X i) * count (s.erase i) X l := by
  simp [count,inj]

def rise (p : Ball) : List Ball :=
  [⟨p.x+1,p.y,p.z⟩,⟨p.x,p.y+1,p.z⟩,⟨p.x,p.y,p.z+1⟩]

theorem rise_sum (p a : Ball) (ha : a.valid m) :
    ((rise p).map (fun q => (slot q).f a)).sum = (m - (p.size:ℤ)) * (slot p).f a := by
  simp [rise, slot, fall, sym, Ball.size, valid_size ha]
  ring

def inc : List Ball → List (List Ball)
  | [] => []
  | p :: l => (rise p).map (· :: l) ++ (inc l).map (p :: ·)

theorem cost_inc {l r} (h : r ∈ inc l) : cost r = cost l + 1 := by
  induction l generalizing r with
  | nil => simp [inc] at h
  | cons p l ih =>
    simp only [inc,List.mem_append,List.mem_map] at h
    rcases h with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · simp [rise] at hq
      rcases hq with rfl | rfl | rfl <;> simp [Ball.size] <;> omega
    · simp only [cost_cons,ih hq]; omega

theorem inc_sum (hx : good s X m) (l : List Ball) :
    ((inc l).map (count s X)).sum =
      ((l.length:ℤ)*m - cost l) * count s X l := by
  induction l generalizing s with
  | nil => simp [inc, cost, wt]
  | cons p l ih =>
    rw [inc,List.map_append,List.sum_append,List.map_map,List.map_map]
    simp only [Function.comp_def, count_cons, cost_cons, List.length_cons]
    rw [← exchange s (rise p) (fun i q => (slot q).f (X i) * count (s.erase i) X l),
        ← exchange s (inc l) (fun i r => (slot p).f (X i) * count (s.erase i) X r),
        ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i hi
    have h' : good (s.erase i) X m := fun j hj => hx j (mem_of_mem_erase hj)
    rw [List.sum_map_mul_right, rise_sum p _ (hx i hi), List.sum_map_mul_left, ih h']
    push_cast
    ring

def unitRow : Ball := ⟨1,0,0⟩

theorem fresh (hx : good s X m) (l : List Ball) :
    count s X (l ++ [unitRow]) =
      2 * m * ((s.card:ℤ) - l.length) * count s X l := by
  induction l generalizing s with
  | nil =>
    rw [List.nil_append,count_cons]
    have e : ∀ i ∈ s, (slot unitRow).f (X i) * count (s.erase i) X [] = 2 * (m:ℤ) := by
      intro i hi
      simp [slot,unitRow,fall,sym,count,inj,valid_size (hx i hi)]
      ring
    rw [sum_congr rfl e]
    simp [count,inj]; ring
  | cons p l ih =>
    rw [List.cons_append, count_cons, count_cons, mul_sum]
    apply sum_congr rfl
    intro i hi
    have h' : good (s.erase i) X m := fun j hj => hx j (mem_of_mem_erase hj)
    rw [List.length_cons,ih h',card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨i,hi⟩)]
    push_cast
    ring

theorem step (hx : good s X m) (l : List Ball) :
    2 * ((s.card:ℤ)*m - cost l) * count s X l =
    count s X (l ++ [unitRow]) + 2 * ((inc l).map (count s X)).sum := by
  rw [fresh hx,inc_sum hx]; ring

theorem lower (hx : good s X m) (hy : good t Y m) (he : s.card = t.card)
    (hk : k+1 ≤ s.card*m) (e : Deck s t X Y (k+1)) : Deck s t X Y k := by
  intro l hl
  have h1 := e (l ++ [unitRow]) (by simp [cost, wt, unitRow, slot, Ball.size] at hl ⊢; omega)
  have h2 : (inc l).map (count s X) = (inc l).map (count t Y) := by
    apply List.map_congr_left
    intro r hr; exact e r (by rw [cost_inc hr,hl])
  have a := step hx l
  rw [h1,h2,← step hy,← he] at a
  have gt : (cost l:ℤ) < (s.card:ℤ) * m := by exact_mod_cast (show cost l < s.card*m by omega)
  exact mul_left_cancel₀ (by omega : 2 * ((s.card:ℤ)*m - cost l) ≠ 0) a

theorem deck_rows (hx : good s X m) (hy : good t Y m) (he : s.card = t.card)
    (hk : k ≤ s.card*m) (e : Deck s t X Y k) : Rows s t X Y k := by
  have all (r : ℕ) (h : r ≤ k) : Deck s t X Y r := by
    induction k, h using Nat.le_induction with
    | base => exact e
    | succ k _ ih => exact ih (by omega) (lower hx hy he hk e)
  intro i j r h
  have a := all _ h [⟨i,j,r⟩] (by simp [cost,wt,slot,Ball.size])
  simpa [count,inj,slot,Match,one] using a

theorem moments_deck (hx : good s X m) (hy : good t Y m)
    (h : Moments s t X Y k) : Deck s t X Y k := by
  intro l hl
  let P := fun a : Test Ball => Form m a.w a.f
  have hp : ∀ a b, P a → P b → P (fuse a b) :=
    fun _ _ ha hb => Form.mul ha hb
  apply transfer hp (s:=s) (t:=t) (X:=X) (Y:=Y) (k:=k)
    (fun _ ha hw => Form.agree ha hx hy h hw) (l.map slot) _ hl.le
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact fallForm m b.x b.y b.z

theorem deck_iff (hx : good s X m) (hy : good t Y m) (he : s.card = t.card)
    (hk : k ≤ s.card*m) : Deck s t X Y k ↔ Moments s t X Y k :=
  ⟨fun e => rows_moments (deck_rows hx hy he hk e), moments_deck hx hy⟩
end Ultra
