module

public import Ultra.Cap

@[expose] public section
namespace Ultra
open Finset

def norm (a : Ball) : Ball :=
  if a.x ≤ a.y then
    if a.y ≤ a.z then a
    else if a.x ≤ a.z then ⟨a.x,a.z,a.y⟩ else ⟨a.z,a.x,a.y⟩
  else if a.x ≤ a.z then ⟨a.y,a.x,a.z⟩
    else if a.y ≤ a.z then ⟨a.y,a.z,a.x⟩ else ⟨a.z,a.y,a.x⟩

theorem norm_valid (a : Ball) (h : 0 < a.x ∧ 0 < a.y ∧ 0 < a.z) :
    (norm a).valid a.size := by
  unfold norm Ball.valid Ball.size
  split_ifs <;> simp_all <;> omega

theorem norm_sym (a : Ball) (f g h : ZF) : sym f g h (norm a) = sym f g h a := by
  unfold norm; split_ifs <;> simp only [sym] <;> ring

def join (d : ℕ) (X Y : Host) : Host := fun i => if i < d then X i else Y (i-d)
def left (a : Ball) : Ball := ⟨a.x+1,a.y,a.z⟩
def right (a : Ball) : Ball := ⟨a.x,a.y,a.z+1⟩

def side : ℕ → Bool → Host
  | 0, b => fun _ => if b then ⟨2,1,1⟩ else ⟨1,2,1⟩
  | n+1, b => join (2^n) (left ∘ side n b) (right ∘ side n (!b))

theorem bounds (n : ℕ) (b : Bool) (i : ℕ) :
    let a := side n b i
    0 < a.x ∧ 0 < a.y ∧ 0 < a.z ∧ a.size = n+4 ∧
      a.x ≤ n+2 ∧ a.y ≤ 2 ∧ a.z ≤ n+1 ∧ (b = false → a.x ≤ n+1) := by
  induction n generalizing b i with
  | zero => cases b <;> simp [side,Ball.size]
  | succ n ih =>
    simp only [side,join]
    split
    · have h := ih b i
      simp [Function.comp,left,Ball.size] at h ⊢
      cases b <;> simp at h ⊢ <;> omega
    · have h := ih (!b) (i-2^n)
      simp [Function.comp,right,Ball.size] at h ⊢
      omega

theorem join_one (d : ℕ) (X Y : Host) (f : FunB) :
    one (range (d+d)) (join d X Y) f = one (range d) X f + one (range d) Y f := by
  simp only [one, sum_range_add]
  congr 1
  · apply sum_congr rfl; intro i hi; simp [join, mem_range.mp hi]
  · apply sum_congr rfl; intro i hi; simp [join]

def mon (p q r : ℕ) (a : Ball) : ℤ := fall p a.x * fall q a.y * fall r a.z

theorem plus_fall (x p : ℕ) :
    fall p (x+1:ℕ) = fall p x + p * fall (p-1) x := by
  cases p with
  | zero => simp [fall]
  | succ p =>
    have e := pred_rec p (x+1)
    simp at e ⊢
    linear_combination e

def measure (n : ℕ) (b : Bool) (f : FunB) := one (range (2^n)) (side n b) f

theorem split_sum (n : ℕ) (b : Bool) (p q r : ℕ) :
    measure (n+1) b (mon p q r) =
    measure n b (mon p q r) + (p:ℤ)*measure n b (mon (p-1) q r) +
    (measure n (!b) (mon p q r) + (r:ℤ)*measure n (!b) (mon p q (r-1))) := by
  unfold measure
  rw [pow_succ,mul_two,side,join_one]
  simp only [one,mul_sum,← sum_add_distrib]
  apply sum_congr rfl; intro i _; simp only [Function.comp_apply,mon,left,right,plus_fall]; ring

theorem vanish (n p q r : ℕ) (h : p+q+r ≤ n) :
    measure n true (mon p q r) = measure n false (mon p q r) := by
  induction n generalizing p q r with
  | zero =>
    obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    obtain rfl : r = 0 := by omega
    simp [measure,one,mon,fall]
  | succ n ih =>
    rw [split_sum,split_sum]
    have l : (p:ℤ) * measure n true (mon (p-1) q r) =
        (p:ℤ) * measure n false (mon (p-1) q r) := by
      by_cases e : p = 0
      · simp [e]
      · rw [ih _ _ _ (by omega)]
    have t : (r:ℤ) * measure n true (mon p q (r-1)) =
        (r:ℤ) * measure n false (mon p q (r-1)) := by
      by_cases e : r = 0
      · simp [e]
      · rw [ih _ _ _ (by omega)]
    simp only [Bool.not_false,Bool.not_true,l,t]; ring

def family (n : ℕ) (b : Bool) := norm ∘ side n b

theorem family_good (n : ℕ) (b : Bool) : good (range (2^n)) (family n b) (n+4) := by
  intro i _
  obtain ⟨h1,h2,h3,h4,_⟩ := bounds n b i
  rw [← h4]
  exact norm_valid _ ⟨h1,h2,h3⟩

theorem family_rows (n : ℕ) :
    Rows (range (2^n)) (range (2^n)) (family n true) (family n false) n := by
  intro p q r h
  have eq (b : Bool) : one (range (2^n)) (family n b) (sym (fall p) (fall q) (fall r)) =
      measure n b (mon p q r) + measure n b (mon p r q) +
      (measure n b (mon r p q) + measure n b (mon q p r)) +
      (measure n b (mon q r p) + measure n b (mon r q p)) := by
    simp only [family,Function.comp_def,one,norm_sym,measure,← sum_add_distrib]
    apply sum_congr rfl; intro i _; simp only [sym,mon]; ring
  unfold Match
  rw [eq,eq]
  rw [vanish n p q r h, vanish n p r q (by omega), vanish n r p q (by omega),
      vanish n q p r (by omega), vanish n q r p (by omega), vanish n r q p (by omega)]

theorem max_at_zero (n : ℕ) : (side n true 0).x = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : 0 < 2^n := pow_pos (by decide) _
    simp [side,join,h,left,ih]

theorem norm_max (a : Ball) : (norm a).z = max a.x (max a.y a.z) := by
  unfold norm; split_ifs <;> (try dsimp) <;> omega

theorem family_ne (n : ℕ) (hn : 1 ≤ n) :
    ¬ Iso (range (2^n)) (range (2^n)) (family n true) (family n false) := by
  intro h
  let p := family n true 0
  have e := (iso_hist (family_good n true) (family_good n false)).mp h p
  have pos : 0 < ((range (2^n)).filter fun i => family n true i = p).card :=
    card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_range.mpr (pow_pos (by decide) _),rfl⟩⟩
  rw [e] at pos
  obtain ⟨i,hi⟩ := card_pos.mp pos
  have he := congrArg Ball.z (mem_filter.mp hi).2
  simp only [p,family, Function.comp_apply,norm_max,max_at_zero] at he
  obtain ⟨_,_,_,_,_,y,z,x⟩ := bounds n false i
  specialize x rfl
  omega

end Ultra
