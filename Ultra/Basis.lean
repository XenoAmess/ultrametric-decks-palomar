module

public import Ultra.Form

@[expose] public section
namespace Ultra
open Finset

def fall : ℕ → ZF
  | 0 => fun _ => 1
  | n+1 => fun x => (x-n) * fall n x

theorem fall_nat (r x : ℕ) : fall r x = (x.descFactorial r : ℤ) := by
  induction r with
  | zero => simp [fall]
  | succ r ih =>
    simp only [fall, ih, Nat.descFactorial_succ, Nat.cast_mul]
    by_cases h : r ≤ x
    · rw [Nat.cast_sub h]
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge h)]

def mix (p q : ℕ) : ZF := fun x => x^p * fall q x

theorem rotate (f g h : ZF) : sym f g h = sym g h f := by
  funext a; unfold sym; ring

theorem rec_sym (p q : ℕ) (g h : ZF) :
    sym (mix p (q+1)) g h =
      fun a => sym (mix (p+1) q) g h a - q * sym (mix p q) g h a := by
  funext a
  simp only [sym, mix, fall, pow_succ]; ring

theorem rec_rev (p q : ℕ) (g h : ZF) :
    sym (mix (p+1) q) g h =
      fun a => sym (mix p (q+1)) g h a + q * sym (mix p q) g h a := by
  rw [rec_sym]
  funext a; ring

theorem descend {m b : ℕ} {g h : ZF}
    (e : ∀ r, Form m (r+b) (sym (pw r) g h)) (n : ℕ) :
    Form m (n+b) (sym (fall n) g h) := by
  have aux (q p : ℕ) : Form m (p+q+b) (sym (mix p q) g h) := by
    induction q generalizing p with
    | zero =>
      have eq : mix p 0 = pw p := by funext a; simp [mix,pw,fall]
      rw [eq]; exact e p
    | succ q ih =>
      rw [rec_sym]
      exact ((ih (p+1)).up (by omega)).sub (((ih p).smul q).up (by omega))
  have ef : mix 0 n = fall n := by funext a; simp [mix]
  simpa only [ef,zero_add] using aux n 0

theorem fallForm (m i j k : ℕ) : Form m (i+j+k) (sym (fall i) (fall j) (fall k)) := by
  rw [Nat.add_assoc]
  apply descend
  intro p
  rw [rotate, show p+(j+k)=j+(k+p) by omega]
  apply descend
  intro q
  rw [rotate, show q+(k+p)=k+(p+q) by omega]
  apply descend
  intro r
  rw [rotate, show r+(p+q)=p+q+r by omega]
  exact symForm m p q r

variable {s t : Ids} {X Y : Host} {k b : ℕ}
def Match (s t : Ids) (X Y : Host) (f : FunB) := one s X f = one t Y f

theorem ascend {g h : ZF}
    (e : ∀ r, r+b ≤ k → Match s t X Y (sym (fall r) g h)) (n : ℕ) (hn : n+b ≤ k) :
    Match s t X Y (sym (pw n) g h) := by
  have aux (p q : ℕ) (hp : p+q+b ≤ k) : Match s t X Y (sym (mix p q) g h) := by
    induction p generalizing q with
    | zero =>
      have eq : mix 0 q = fall q := by funext a; simp [mix]
      rw [eq]; exact e q (by omega)
    | succ p ih =>
      rw [rec_rev]
      have h1 := ih (q+1) (by omega)
      have h2 := ih q (by omega)
      simp only [Match, one, sum_add_distrib, ← mul_sum] at h1 h2 ⊢
      rw [h1,h2]
  have ef : mix n 0 = pw n := by funext a; simp [mix, pw, fall]
  simpa only [ef] using aux n 0 (by omega)

def Rows (s t : Ids) (X Y : Host) (k : ℕ) :=
  ∀ i j l, i+j+l ≤ k → Match s t X Y (sym (fall i) (fall j) (fall l))

theorem row_pw (e : Rows s t X Y k) (i j l : ℕ) (h : i+j+l ≤ k) :
    Match s t X Y (sym (pw i) (pw j) (pw l)) := by
  apply ascend (k:=k) (b:=j+l) _ i (by omega)
  intro p hp
  rw [rotate]
  apply ascend (k:=k) (b:=l+p) _ j (by omega)
  intro q hq
  rw [rotate]
  apply ascend (k:=k) (b:=p+q) _ l (by omega)
  intro r hr
  exact e r p q (by omega)

def mixed (i j a b c : ℕ) (x : Ball) :=
  term i j x * sym (pw a) (pw b) (pw c) x

theorem mulV (i j a b c : ℕ) : mixed i (j+1) a b c = mixed i j (a+1) (b+1) (c+1) := by
  funext x
  simp [mixed,term,pw,sym,pow_succ,V,Ball.v]; ring

theorem mulU (i j a b c : ℕ) : mixed (i+1) j a b c =
    fun x => mixed i j (a+1) (b+1) c x + mixed i j a (b+1) (c+1) x +
      mixed i j (a+1) b (c+1) x := by
  funext x
  simp [mixed,term,pw,sym,pow_succ,U,Ball.u]; ring

theorem rows_moments (e : Rows s t X Y k) : Moments s t X Y k := by
  have aux (i j a b c : ℕ) (h : 2*i+3*j+a+b+c ≤ k) : Match s t X Y (mixed i j a b c) := by
    induction i generalizing a b c with
    | zero =>
      induction j generalizing a b c with
      | zero =>
        have eq : mixed 0 0 a b c = sym (pw a) (pw b) (pw c) := by
          funext x; simp [mixed,term]
        rw [eq]
        exact row_pw e _ _ _ (by omega)
      | succ j ih => rw [mulV]; exact ih _ _ _ (by omega)
    | succ i ih =>
      rw [mulU]
      have h1 := ih (a+1) (b+1) c (by omega)
      have h2 := ih a (b+1) (c+1) (by omega)
      have h3 := ih (a+1) b (c+1) (by omega)
      simp only [Match,one,sum_add_distrib] at h1 h2 h3 ⊢
      rw [h1,h2,h3]
  intro i j hij
  have p := aux i j 0 0 0 (by omega)
  have eq : ∀ x, mixed i j 0 0 0 x = 6 * term i j x := by
    intro x; simp [mixed,sym,pw]; ring
  simp only [Match,one,eq,← mul_sum] at p
  exact mul_left_cancel₀ (by decide : (6:ℤ) ≠ 0) p

end Ultra

namespace Ultra.Sieve
def fold (p n : ℕ) : ℕ → ℕ
  | 0 => n
  | e+1 => fold p (n ||| (n >>> (p * 2^e))) e

end Ultra.Sieve
