module

public import Ultra.Counting

@[expose] public section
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

theorem cell_count (Z : ℕ → ℕ) (i p : ℕ) :
    (orderCell p).f (Z i) = fac p * num (pick ∘ Z) card i p := by
  rw [num, sum_boole]
  have h : ((pick ∘ Z) i).filter (fun z => p = z.card) = powersetCard p (range (Z i)) := by
    simp [pick,powersetCard_eq_filter,eq_comm]
  rw [h,card_powersetCard,card_range]
  simp [fac,orderCell,fall_nat,Nat.descFactorial_eq_factorial_mul_choose]

theorem row_count (p a : Ball) :
    inj (cells a) {0,1,2} ((triple p).map orderCell) = (slot p).f a := by
  have t1 : ({0,1,2} : Ids).erase 1 = {0,2} := by decide
  have t2 : ({0,1,2} : Ids).erase 2 = {0,1} := by decide
  have e0 : ({0,1,2} : Ids).erase 0 = {1,2} := by decide
  have e1 : ({1,2} : Ids).erase 2 = {1} := by decide
  have e2 : ({0,2} : Ids).erase 2 = {0} := by decide
  have e3 : ({0,1} : Ids).erase 1 = {0} := by decide
  norm_num [slot,sym,triple,inj,cells,orderCell,t1,t2,e0,e1,e2,e3]
  ring

theorem three_freq (a p : Ball) :
    freq (pick ∘ cells a) card {0,1,2} (List.map id (triple p)) =
      (∑ x ∈ selection a, if profile p = drawn x then 1 else 0 : ℤ) := by
  unfold freq
  rw [enumerated _ _ (by decide : (0:ℕ) ∉ ({1,2} : Ids))]
  simp_rw [enumerated _ _ (by decide : (1:ℕ) ∉ ({2} : Ids))]
  rw [selection,sum_product]
  apply sum_congr rfl
  intro x _
  rw [sum_product]
  apply sum_congr rfl
  intro y _
  change enumerate _ _ (insert 2 ∅) _ = _
  rw [enumerated _ _ (by decide : (2:ℕ) ∉ (∅ : Ids))]
  apply sum_congr rfl
  intro z _
  simp only [enumerate,toList_empty,scan,List.map_id]
  change (if drawn (x,y,z) = profile p then (1:ℤ) else 0) = _
  by_cases h : drawn (x,y,z) = profile p
  · simp [h]
  · simp [h,Ne.symm h]

theorem row_choose (X : Host) (i : ℕ) (p : Ball) :
    (slot p).f (X i) = rowFactor p * num (selection ∘ X) drawn i (profile p) := by
  rw [← row_count,convert_count _ _ (cells (X i)) orderCell id fac
    (cell_count (cells (X i))) _ _ (by change ({0,1,2}:Ids).card = 3; decide),three_freq]; rfl

theorem row_pos (p : Ball) : 0 < rowFactor p := by
  apply adjust_pos
  intro n; unfold fac; exact_mod_cast Nat.factorial_pos n

noncomputable def frequency (s : Ids) (X : Host) (l : List Ball) :=
  freq (selection ∘ X) drawn s (l.map profile)

theorem double_count (s : Ids) (X : Host) (l : List Ball) (h : s.card = l.length) :
    count s X l = adjust profile rowFactor l * frequency s X l :=
  convert_count _ _ X slot profile rowFactor (row_choose X) s l h

def emptySlots : Ball := ⟨0,0,0⟩

theorem pad (s : Ids) (X : Host) (l : List Ball) :
    count s X (l ++ [emptySlots]) = 6 * ((s.card:ℤ) - l.length) * count s X l := by
  induction l generalizing s with
  | nil =>
    simp [count,inj,slot,emptySlots,sym,fall]
    ring
  | cons a l ih =>
    rw [List.cons_append,count_cons,count_cons,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [ih,card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),List.length_cons]
    push_cast; ring

theorem overflow (s : Ids) (X : Host) (l : List Ball) (h : s.card < l.length) :
    count s X l = 0 := by
  induction l generalizing s with
  | nil => simp at h
  | cons p l ih =>
    rw [count_cons]
    apply sum_eq_zero
    intro i hi
    rw [ih _ (by rw [card_erase_of_mem hi]; have := card_pos.mpr ⟨i,hi⟩; simp at h; omega),mul_zero]

def Subsets (s t : Ids) (X Y : Host) (k : ℕ) :=
  ∀ l : List Ball, l.length = s.card → cost l = k → frequency s X l = frequency t Y l

theorem subsets_iff {s t : Ids} {X Y : Host} {k : ℕ} (he : s.card = t.card) :
    Subsets s t X Y k ↔ Deck s t X Y k := by
  have exact_slots (l : List Ball) (hl : l.length = s.card) :
      count s X l = count t Y l ↔ frequency s X l = frequency t Y l := by
    rw [double_count _ _ _ hl.symm,double_count _ _ _ (hl.trans he).symm,
        mul_right_inj' (ne_of_gt (adjust_pos profile rowFactor row_pos l))]
  refine ⟨fun p l hl => ?_,fun p l h hl => (exact_slots l h).mp (p l hl)⟩
  by_cases large : s.card < l.length
  · rw [overflow _ _ _ large,overflow _ _ _ (by omega)]
  suffices ∀ n : ℕ, ∀ r : List Ball, r.length+n=s.card → cost r=k →
      count s X r = count t Y r from this (s.card-l.length) l (by omega) hl
  intro n
  induction n with
  | zero => intro r hr h; exact (exact_slots r hr).mpr (p r hr h)
  | succ n ih =>
    intro r hr h
    have hh := ih (r++[emptySlots]) (by simp;omega)
      (by simpa [cost,wt,slot,emptySlots,Ball.size] using h)
    rw [pad,pad,← he] at hh
    exact mul_left_cancel₀ (by omega : 6 * ((s.card:ℤ)-r.length) ≠ 0) hh

theorem subset_moments {s t : Ids} {X Y : Host} {m k : ℕ} (hx : good s X m)
    (hy : good t Y m) (he : s.card = t.card) (hk : k ≤ s.card*m) :
    Subsets s t X Y k ↔ Moments s t X Y k :=
  (subsets_iff he).trans (deck_iff hx hy he hk)

theorem subsets_recover (b m k : ℕ) :
    Recovers b m k ↔ ∀ {s t : Ids} {X Y : Host}, s.card = b → t.card = b →
      good s X m → good t Y m → Subsets s t X Y k → Iso s t X Y := by
  constructor
  · intro h s t X Y hs ht hx hy e
    exact h hs ht hx hy ((subsets_iff (hs.trans ht.symm)).mp e)
  · intro h s t X Y hs ht hx hy e
    exact h hs ht hx hy ((subsets_iff (hs.trans ht.symm)).mpr e)

end Ultra.Cards
