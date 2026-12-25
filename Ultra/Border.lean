module

public import Ultra.Converse

@[expose] public section

namespace Ultra.Border
open Finset

abbrev Fn := ℤ → ℤ
def evalSum (D : Finset ℤ) (f : Fn) (i : ℕ) := ∑ z ∈ D, z^i*f z

/-- Vanishing up to, but excluding, the last d+1 positions. -/
def Low (D : Finset ℤ) (f : Fn) (d : ℕ) :=
  ∀ i, i+d+1 < D.card → evalSum D f i = 0

variable {D : Finset ℤ} {δ f g : Fn} {d e : ℕ}

theorem linear (D : Finset ℤ) (δ f g : Fn) (a b : ℤ) (i : ℕ) :
    evalSum D (fun z => δ z * (a*f z - b*g z)) i =
    a * evalSum D (fun z => δ z*f z) i - b * evalSum D (fun z => δ z*g z) i := by
  unfold evalSum
  rw [mul_sum,mul_sum,← sum_sub_distrib]; apply sum_congr rfl; intros; ring

theorem shift_index (D : Finset ℤ) (f : Fn) (i k : ℕ) :
    evalSum D (fun z => f z*z^k) i = evalSum D f (i+k) := by
  apply sum_congr rfl; intros; ring

theorem last_ne (v : ∀ z ∈ D, δ z ≠ 0) (h : Low D δ 0) (p : 0 < D.card) :
    evalSum D δ (D.card-1) ≠ 0 := by
  intro bad
  obtain ⟨a,ha⟩ := card_pos.mp p
  apply v a ha
  apply separate D δ _ a ha
  intro i hi
  by_cases l : i = D.card-1
  · subst i; exact bad
  · exact h _ (by omega)

theorem product (v : ∀ z ∈ D, δ z ≠ 0) (h : Low D δ 0)
    (hf : Low D (fun z => δ z * f z) d) (hg : Low D (fun z => δ z * g z) e) :
    Low D (fun z => δ z * (f z * g z)) (d+e) := by
  induction d generalizing f with
  | zero =>
    intro i hi
    let a := evalSum D δ (D.card-1)
    let b := evalSum D (fun z => δ z*f z) (D.card-1)
    have ha : a ≠ 0 := last_ne v h (by omega)
    have rel : ∀ z ∈ D, a*f z = b := by
      intro z hz
      apply sub_eq_zero.mp
      apply mul_left_cancel₀ (v z hz)
      rw [mul_zero]
      apply separate D (fun x => δ x*(a*f x - b)) _ _ hz
      intro j hj
      have id := linear D δ f (fun _ => 1) a b j
      simp only [mul_one] at id
      change evalSum D _ _ = _
      rw [id]
      by_cases p : j = D.card-1
      · subst j; dsimp [a,b]; ring
      · rw [hf _ (by omega),h _ (by omega)]; ring
    apply mul_left_cancel₀ ha
    rw [mul_zero,← mul_zero b,← hg i (by omega)]
    unfold evalSum; rw [mul_sum,mul_sum]
    apply sum_congr rfl; intro z hz
    linear_combination z^i * δ z * g z * rel z hz
  | succ d ih =>
    intro i hi
    let a := evalSum D δ (D.card-1)
    let j := D.card-(d+1)-1
    let b := evalSum D (fun z => δ z*f z) j
    have ha : a ≠ 0 := last_ne v h (by omega)
    have h' : Low D (fun z => δ z * (a*f z - b*z^(d+1))) d := by
      intro k hk
      rw [linear,shift_index]
      by_cases eq : k = j
      · subst k; rw [show j+(d+1) = D.card-1 by unfold j;omega]; dsimp [a,b]; ring
      · rw [hf _ (by unfold j at eq;omega),h _ (by unfold j at eq;omega)]; ring
    have q := ih h' i (by omega)
    have r := hg (i+(d+1)) (by omega)
    apply mul_left_cancel₀ ha
    rw [mul_zero]
    calc
      _ = evalSum D (fun z => δ z*((a*f z - b*z^(d+1))*g z)) i +
          b*evalSum D (fun z => δ z*g z) (i+(d+1)) := by
            unfold evalSum
            rw [mul_sum,mul_sum,← sum_add_distrib]
            apply sum_congr rfl; intros; ring
      _ = _ := by rw [q,r];ring

def part (X Y : Fn) (z : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => X z + Y z
  | n+2 => (X z + Y z)*part X Y z (n+1) - (X z * Y z)*part X Y z n

theorem diff (X Y : Fn) (z : ℤ) (n : ℕ) :
    (X z - Y z)*part X Y z n = X z^(n+1)-Y z^(n+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [part]
    | 1 => rw [part];ring
    | k+2 =>
      rw [part]
      linear_combination (X z+Y z)*ih (k+1) (by omega) - X z*Y z*ih k (by omega)

def layer (D : Finset ℤ) (X Y : Fn) (j : ℕ) :=
  ∀ i, 2*i+3*j ≤ 2*D.card → evalSum D (fun z => X z^j-Y z^j) i = 0

theorem split_layer (D : Finset ℤ) (X Y : Fn) (n : ℕ) :
    layer D X Y (n+1) ↔ Low D (fun z => (X z-Y z)*part X Y z n) (3*n/2) := by
  simp only [layer,Low,diff]
  exact forall_congr' fun i => imp_congr (by omega) Iff.rfl

theorem three_layers {X Y : Fn} (v : ∀ z ∈ D, X z ≠ Y z)
    (l1 : layer D X Y 1) (l2 : layer D X Y 2) (l3 : layer D X Y 3) :
    ∀ j, layer D X Y j := by
  let δ := fun z => X z-Y z
  have nz : ∀ z ∈ D, δ z ≠ 0 := fun z hz => sub_ne_zero.mpr (v z hz)
  have z0 := (split_layer D X Y 0).mp l1
  have h : Low D δ 0 := by simpa [part,δ] using z0
  have g : Low D (fun z => δ z * (X z+Y z)) 1 := by
    simpa [part,δ] using (split_layer D X Y 1).mp l2
  have u : Low D (fun z => δ z * (X z*Y z)) 3 := by
    have s := product nz h g g
    have t := (split_layer D X Y 2).mp l3
    intro i hi
    rw [show (fun z => δ z * (X z*Y z)) =
        (fun z => δ z*((X z+Y z)*(X z+Y z)) - δ z * part X Y z 2) by
          funext z; simp [part];ring]
    have sub (f g : Fn) : evalSum D (fun z => f z - g z) i =
        evalSum D f i - evalSum D g i := by simp [evalSum,mul_sub,sum_sub_distrib]
    rw [sub,s i (by omega),t i (by omega),sub_self]
  have aux (n : ℕ) : Low D (fun z => δ z * part X Y z n) (3*n/2) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => exact z0
      | 1 => exact g
      | k+2 =>
        intro i hi
        have a := product nz h g (ih (k+1) (by omega)) i (by omega)
        have b := product nz h u (ih k (by omega)) i (by omega)
        unfold evalSum at a b ⊢
        simp only [part,mul_sub,sum_sub_distrib]
        linear_combination a - b
  intro j
  cases j with
  | zero => simp [layer,evalSum]
  | succ n => exact (split_layer D X Y n).mpr (aux n)

end Ultra.Border
