module

public import Ultra.Injection

@[expose] public section

namespace Ultra
open Finset
def atom : Test ℤ := ⟨1, id⟩

theorem top (s : Ids) (X : ℕ → ℤ) (n : ℕ) (hn : s.card = n) :
    inj X s (List.replicate n atom) = (n.factorial : ℤ) * ∏ i ∈ s, X i := by
  induction n generalizing s with
  | zero =>
    simp [card_eq_zero.mp hn, inj]
  | succ n ih =>
    rw [List.replicate_succ, inj]
    calc
      _ = ∑ _i ∈ s, ((n.factorial : ℤ) * ∏ i ∈ s, X i) := by
        apply sum_congr rfl
        intro i hi
        rw [ih _ (by rw [card_erase_of_mem hi, hn]; omega), ← prod_erase_mul s X hi]
        dsimp [atom]
        ring
      _ = _ := by simp [hn, Nat.factorial_succ]; ring

def Powers (s t : Ids) (X Y : ℕ → ℤ) (n : ℕ) :=
  ∀ j ≤ n, ∑ i ∈ s, X i ^ j = ∑ i ∈ t, Y i ^ j

variable {s t : Ids} {X Y : ℕ → ℤ} {n : ℕ}

theorem shift (h : Powers s t X Y n) (c : ℤ) :
    Powers s t (fun i => X i - c) (fun i => Y i - c) n := by
  have aux : ∀ a b, a+b ≤ n →
      ∑ i ∈ s, X i ^ a * (X i - c) ^ b = ∑ i ∈ t, Y i ^ a * (Y i - c) ^ b := by
    intro a b
    induction b generalizing a with
    | zero => intro hab; simpa using h a (by omega)
    | succ b ih =>
      intro hab
      have form (x : ℤ) : x ^ a * (x-c) ^ (b+1) =
          x ^ (a+1) * (x-c)^b - c * (x^a * (x-c)^b) := by ring
      simp only [form, sum_sub_distrib, ← mul_sum, ih (a+1) (by omega), ih a (by omega)]
  intro j hj
  simpa using aux 0 j (by omega)

theorem product_eq (hs : s.card = n) (ht : t.card = n) (h : Powers s t X Y n) :
    ∏ i ∈ s, X i = ∏ i ∈ t, Y i := by
  let P := fun a : Test ℤ => ∀ x, a.f x = x^a.w
  have hp : ∀ a b, P a → P b → P (fuse a b) := by
    intro a b ha hb x
    simp [fuse, ha x, hb x, pow_add]
  have eq : ∀ a, P a → a.w ≤ n → one s X a.f = one t Y a.f := by
    intro a ha hw
    simp only [one, show ∀ x, a.f x = x^a.w from ha, h a.w hw]
  have w : wt (List.replicate n atom) = n := by
    suffices ∀ d, wt (List.replicate d atom) = d from this n
    intro d
    induction d with
    | zero => rfl
    | succ d ih => rw [List.replicate_succ, wt_cons, ih, Nat.add_comm]; rfl
  have e := transfer hp eq (List.replicate n atom) (by
    intro a ha
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp ha
    intro x; simp [atom]) w.le
  rw [top _ _ _ hs, top _ _ _ ht] at e
  exact mul_left_cancel₀ (by exact_mod_cast n.factorial_ne_zero : (n.factorial : ℤ) ≠ 0) e

def hist (s : Ids) (X : ℕ → ℤ) (x : ℤ) := (s.filter fun i => X i = x).card

theorem powers_hist (hs : s.card = n) (ht : t.card = n) (h : Powers s t X Y n) :
    ∀ x, hist s X x = hist t Y x := by
  induction n generalizing s t with
  | zero => simp [card_eq_zero.mp hs, card_eq_zero.mp ht, hist]
  | succ n ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < s.card)
    have e := product_eq hs ht (shift h (X i))
    have z : (∏ a ∈ s, (X a - X i)) = 0 := prod_eq_zero_iff.mpr ⟨i,hi,sub_self _⟩
    rw [e] at z
    obtain ⟨j,hj,hij⟩ := prod_eq_zero_iff.mp z
    have eq : Y j = X i := sub_eq_zero.mp hij
    have p : Powers (s.erase i) (t.erase j) X Y n := by
      intro r hr
      rw [sum_erase_eq_sub hi, sum_erase_eq_sub hj, eq, h r (by omega)]
    have hh := ih (by rw [card_erase_of_mem hi,hs]; omega)
      (by rw [card_erase_of_mem hj,ht]; omega) p
    intro x
    have step (S : Ids) (F : ℕ → ℤ) (a : ℕ) (ha : a ∈ S) :
        hist S F x = hist (S.erase a) F x + if F a = x then 1 else 0 := by
      unfold hist
      conv => lhs; rw [← insert_erase ha, filter_insert]
      split <;> simp
    rw [step s X i hi, step t Y j hj, eq, hh]

end Ultra
