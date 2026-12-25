module

public import Ultra.Top

@[expose] public section
namespace Ultra
open Finset

variable {m k b : ℕ} {s t : Ids} {X Y : Host}

def Recovers (b m k : ℕ) :=
  ∀ {s t : Ids} {X Y : Host}, s.card = b → t.card = b → good s X m → good t Y m →
    Deck s t X Y k → Iso s t X Y

/-- The one-dimensional test at the given size, including repetitions. -/
def LocalFree (b m d : ℕ) :=
  ∀ {s t : Ids} {X Y : Host} {z}, s.card = b → t.card = b → good s X m → good t Y m →
    constantU s X z → constantU t Y z → Powers s t (values X) (values Y) d →
      hist s (values X) = hist t (values Y)

def fill (X : Host) (z : ℤ) (a : Ball) : Host :=
  fun i => if U (X i) = z then X i else a

theorem fill_sum (s : Ids) (X : Host) (z : ℤ) (a : Ball) (f : ℤ → ℤ) :
    ∑ i ∈ s, f (values (fill X z a) i) =
      (∑ i ∈ fibre s X z, f (values X i)) +
      ((s.card:ℤ) - (fibre s X z).card) * f (V a) := by
  have eq := card_filter_add_card_filter_not (s:=s) (fun i => U (X i) = z)
  rw [← sum_filter_add_sum_filter_not s (fun i => U (X i) = z)]
  congr 1
  · apply sum_congr rfl; intro i hi; simp [values,fill,(mem_filter.mp hi).2]
  · rw [sum_congr rfl (g:=fun _ => f (V a)) (fun i hi => by simp [values,fill,(mem_filter.mp hi).2])]
    rw [sum_const,nsmul_eq_mul]
    unfold fibre
    congr 1
    omega

theorem fill_good (hx : good s X m) (z : ℤ) {a : Ball} (ha : a.valid m) :
    good s (fill X z a) m := by
  intro i hi; unfold fill; split
  · exact hx i hi
  · exact ha

theorem fill_constant (s : Ids) (X : Host) (z : ℤ) {a : Ball} (ha : U a = z) :
    constantU s (fill X z a) z := by
  intro i _; unfold fill; split <;> assumption

theorem local_criterion (hk : 2*b+1 ≤ k) (hn : k ≤ b*m) :
    Recovers b m k ↔ LocalFree b m (k/3) := by
  constructor
  · intro r s t X Y z hs ht hx hy ux uy h
    have e : Deck s t X Y k := by
      apply moments_deck hx hy
      intro i j w
      rw [by_fibres s X (D:={z}) (fun r hr => by simp [ux r hr]),
          by_fibres t Y (D:={z}) (fun r hr => by simp [uy r hr])]
      have a : fibre s X z = s := filter_eq_self.mpr ux
      have c : fibre t Y z = t := filter_eq_self.mpr uy
      simp only [sum_singleton,localSum,a,c,h j (by omega)]
    have a : fibre s X z = s := filter_eq_self.mpr ux
    have c : fibre t Y z = t := filter_eq_self.mpr uy
    simpa [mult,a,c] using r hs ht hx hy e z
  · intro r s t X Y hs ht hx hy e z
    have h := (high_iff hx hy (hs.trans ht.symm) (by omega : 2*s.card+1 ≤ k)
      (by rw [hs]; exact hn)).mp e z
    have sz := h 0 (by omega)
    simp [localSum] at sz
    by_cases pos : 0 < (fibre s X z).card
    · obtain ⟨i,hi⟩ := card_pos.mp pos
      obtain ⟨his,hiu⟩ := mem_filter.mp hi
      have p : Powers s t (values (fill X z (X i))) (values (fill Y z (X i))) (k/3) := by
        intro j hj
        rw [fill_sum _ _ _ _ (fun x => x^j),fill_sum t _ _ _ (fun x => x^j),sz,hs,ht]
        exact congrArg (· + _) (h j (by omega))
      have u := r hs ht (fill_good hx z (hx i his)) (fill_good hy z (hx i his))
        (fill_constant _ _ _ hiu) (fill_constant _ _ _ hiu) p
      funext w
      have ind (a : Ids) (Z : Host) : ∑ j ∈ a, (if values Z j = w then (1:ℤ) else 0) =
          (hist a (values Z) w : ℤ) := sum_boole _ _
      have a := congrArg (fun f : ℤ → ℕ => (f w : ℤ)) u
      change (hist _ _ w : ℤ) = (hist _ _ w : ℤ) at a
      rw [← ind,← ind,fill_sum _ _ _ _ (fun x => if x = w then 1 else 0),
          fill_sum t _ _ _ (fun x => if x = w then 1 else 0),hs,ht,sz,ind,ind] at a
      exact_mod_cast add_right_cancel a
    · have a := card_eq_zero.mp (show (fibre s X z).card = 0 by omega)
      have c := card_eq_zero.mp (show (fibre t Y z).card = 0 by omega)
      simp [mult,a,c,hist,funext_iff]

theorem monotone (h : Recovers b m k) {j} (hkj : k ≤ j) (hj : j ≤ b*m) : Recovers b m j := by
  intro s t X Y hs ht hx hy e
  apply h hs ht hx hy
  apply moments_deck hx hy
  have r := (deck_iff hx hy (hs.trans ht.symm) (by rw [hs];exact hj)).mp e
  exact fun p q w => r p q (by omega)

def Minimum (b m k : ℕ) :=
  0 < k ∧ k ≤ b*m ∧ Recovers b m k ∧ ∀ j, 0 < j → j < k → ¬ Recovers b m j

theorem minimum_of_pred (hk : 0 < k) (hn : k ≤ b*m) (h : Recovers b m k)
    (p : ¬ Recovers b m (k-1)) : Minimum b m k :=
  ⟨hk,hn,h,fun _ _ hj r => p (monotone r (by omega) (by omega))⟩

end Ultra
