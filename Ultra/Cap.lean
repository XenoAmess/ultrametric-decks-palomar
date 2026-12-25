module

public import Ultra.Top

@[expose] public section
namespace Ultra
open Finset

def predFall (n : ℕ) : ZF := fun x => fall n (x-1)

theorem pred_rec (n : ℕ) (x : ℤ) :
    fall (n+1) x - (n+1:ℕ) * fall n (x-1) = fall (n+1) (x-1) := by
  induction n with
  | zero => simp [fall]
  | succ n ih =>
    change (x - ↑(n+1)) * fall (n+1) x - (↑(n+1+1:ℕ):ℤ)*fall (n+1) (x-1) = (x-1 - ↑(n+1)) * fall (n+1) (x-1)
    have g : fall (n+1) (x-1) = (x-1-n)*fall n (x-1) := rfl
    push_cast at *
    linear_combination (x-(n+1)) * ih - (n+1) * g

variable {m k b : ℕ} {s t : Ids} {X Y : Host}

theorem pred_one {g h : ZF} (e : ∀ r, r+b ≤ k → Match s t X Y (sym (fall r) g h))
    (n : ℕ) (hn : n+b ≤ k) : Match s t X Y (sym (predFall n) g h) := by
  induction n with
  | zero => exact e 0 hn
  | succ n ih =>
    have eq : sym (predFall (n+1)) g h =
        fun a => sym (fall (n+1)) g h a - (n+1:ℕ) * sym (predFall n) g h a := by
      funext a; simp only [sym,predFall,← pred_rec]; ring
    rw [eq]
    have h1 := e (n+1) hn
    have h2 := ih (by omega)
    simp only [Match,one,sum_sub_distrib,← mul_sum] at h1 h2 ⊢
    rw [h1,h2]

def delta (p : Ball) := sym (predFall (p.x-1)) (predFall (p.y-1)) (predFall (p.z-1))

theorem delta_match (e : Rows s t X Y k) (p : Ball) (hp : p.valid m) (hm : m ≤ k+3) :
    Match s t X Y (delta p) := by
  obtain ⟨px,py,pz,ps⟩ := hp
  unfold Ball.size at ps
  unfold delta
  apply pred_one (k:=k) (b:=p.y-1+(p.z-1)) _ _ (by omega)
  intro i hi; rw [rotate]
  apply pred_one (k:=k) (b:=p.z-1+i) _ _ (by omega)
  intro j hj; rw [rotate]
  apply pred_one (k:=k) (b:=i+j) _ _ (by omega)
  intro r hr; exact e r i j (by omega)

theorem pf_nat (n x : ℕ) (hx : 0 < x) :
    predFall (n-1) x = ((x-1).descFactorial (n-1):ℤ) := by
  unfold predFall
  rw [← fall_nat, Nat.cast_sub hx, Nat.cast_one]

theorem pf_pos (n x : ℕ) (hx : 0 < x) (h : n ≤ x) :
    0 < predFall (n-1) x := by
  rw [pf_nat _ _ hx]
  exact_mod_cast Nat.descFactorial_pos.mpr (by omega : n-1 ≤ x-1)

theorem pf_nonneg (n x : ℕ) (hx : 0 < x) :
    0 ≤ predFall (n-1) x := by
  rw [pf_nat _ _ hx]; exact Int.natCast_nonneg _

theorem pf_le {n x : ℕ} (hx : 0 < x) (h : predFall (n-1) x ≠ 0) : n ≤ x := by
  rw [pf_nat _ _ hx] at h
  by_contra! hn
  simp [Nat.descFactorial_eq_zero_iff_lt.mpr (show x-1 < n-1 by omega)] at h

theorem delta_pos {p : Ball} (hp : p.valid m) : 0 < delta p p := by
  obtain ⟨px,py,pz,_⟩ := hp
  have hx := pf_pos p.x _ px le_rfl
  have hy := pf_pos p.y p.y (by omega) le_rfl
  have hz := pf_pos p.z p.z (by omega) le_rfl
  unfold delta sym
  have nn (n x : ℕ) (e : 0 < x) := pf_nonneg n x e
  have xp := nn p.x p.y (by omega)
  have xq := nn p.x p.z (by omega)
  have yp := nn p.y p.x px
  have yq := nn p.y p.z (by omega)
  have zp := nn p.z p.x px
  have zq := nn p.z p.y (by omega)
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos hx (add_pos_of_pos_of_nonneg (mul_pos hy hz)
    (mul_nonneg yq zq))) (mul_nonneg xp (add_nonneg (mul_nonneg yq zp) (mul_nonneg yp hz.le))))
    (mul_nonneg xq (add_nonneg (mul_nonneg yp zq) (mul_nonneg hy.le zp)))

theorem delta_support {p a : Ball} (hp : p.valid m) (ha : a.valid m)
    (h : delta p a ≠ 0) : a = p := by
  have ne {x y : ℤ} (e : x + y ≠ 0) : x ≠ 0 ∨ y ≠ 0 := by omega
  have mul {x y : ℤ} (e : x*y ≠ 0) : x ≠ 0 ∧ y ≠ 0 := by simpa [mul_eq_zero] using e
  obtain ⟨px,py,pz,ps⟩ := hp
  obtain ⟨ax,ay,az,as'⟩ := ha
  unfold Ball.size at ps as'
  have take {i j l : ℕ} (hi : 0 < i) (hj : 0 < j) (hl : 0 < l)
      (e : predFall (p.x-1) i * (predFall (p.y-1) j * predFall (p.z-1) l +
      predFall (p.y-1) l * predFall (p.z-1) j) ≠ 0) :
      p.x ≤ i ∧ ((p.y ≤ j ∧ p.z ≤ l) ∨ (p.y ≤ l ∧ p.z ≤ j)) := by
    refine ⟨pf_le hi (mul e).1,?_⟩
    rcases ne (mul e).2 with g | g
    · exact Or.inl ⟨pf_le hj (mul g).1,pf_le hl (mul g).2⟩
    · exact Or.inr ⟨pf_le hl (mul g).1,pf_le hj (mul g).2⟩
  have facts : a.x = p.x ∧ a.y = p.y ∧ a.z = p.z := by
    unfold delta sym at h
    rcases ne h with g|g
    · rcases ne g with q|q
      · have := take ax (by omega : 0 < a.y) (by omega : 0 < a.z) q; omega
      · have := take (by omega : 0 < a.y) (by omega : 0 < a.z) ax q; omega
    · have := take (by omega : 0 < a.z) ax (by omega : 0 < a.y) g; omega
  obtain ⟨ex,ey,ez⟩ := facts
  cases a; cases p; congr

theorem cap (hx : good s X m) (hy : good t Y m) (he : s.card = t.card)
    (hn : k ≤ s.card*m) (hk : m ≤ k+3) (e : Deck s t X Y k) : Iso s t X Y := by
  rw [iso_hist hx hy]
  intro p
  by_cases hp : p.valid m
  · have value (r : Ids) (Z : Host) (hz : good r Z m) :
        one r Z (delta p) = ((r.filter fun i => Z i = p).card : ℤ) * delta p p := by
      unfold one
      rw [← sum_filter_of_ne (p:=fun i => Z i = p) (fun i hi h => delta_support hp (hz i hi) h)]
      rw [sum_congr rfl (g:=fun _ => delta p p) (fun i hi => by rw [(mem_filter.mp hi).2])]
      simp
    have a := delta_match (deck_rows hx hy he hn e) p hp hk
    unfold Match at a
    rw [value _ _ hx,value _ _ hy] at a
    exact_mod_cast mul_right_cancel₀ (ne_of_gt (delta_pos hp)) a
  · have empty (r : Ids) (Z : Host) (hz : good r Z m) :
        (r.filter fun i => Z i = p) = ∅ := by
      ext i; simp; intro hi e'; exact hp (e' ▸ hz i hi)
    rw [empty s X hx,empty t Y hy]

end Ultra
