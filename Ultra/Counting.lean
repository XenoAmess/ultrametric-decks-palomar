module

public import Ultra.Results
public import Mathlib.Data.Finset.Powerset

@[expose] public section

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

theorem scan_perm {l r : List ℕ} (h : l.Perm r) (F : Multiset β → ℤ) :
    scan C T l F = scan C T r F := by
  induction h generalizing F with
  | nil => rfl
  | cons x _ ih => simp only [scan, ih]
  | swap a b l =>
    rw [scan,scan]
    simp only [scan]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      congrArg (scan C T l) (funext fun _ => congrArg F (Multiset.cons_swap _ _ _))
  | trans _ _ ih jh => exact (ih F).trans (jh F)

theorem enumerated {i : ℕ} {s : Ids} (hi : i ∉ s) (F : Multiset β → ℤ) :
    enumerate C T (insert i s) F =
      ∑ x ∈ C i, enumerate C T s (fun D => F (T x ::ₘ D)) := by
  rw [enumerate,scan_perm C T (toList_insert hi),scan]; rfl

theorem add_test (s : Ids) (F G : Multiset β → ℤ) :
    enumerate C T s (fun D => F D + G D) = enumerate C T s F + enumerate C T s G := by
  induction s using Finset.induction_on generalizing F G with
  | empty => simp [enumerate,scan]
  | @insert i s hi ih =>
    rw [enumerated C T hi,enumerated C T hi,enumerated C T hi,← sum_add_distrib]
    exact sum_congr rfl fun x _ => ih (fun D => F (T x ::ₘ D)) (fun D => G (T x ::ₘ D))

theorem scale_test (s : Ids) (c : ℤ) (F : Multiset β → ℤ) :
    enumerate C T s (fun D => c * F D) = c * enumerate C T s F := by
  induction s using Finset.induction_on generalizing F with
  | empty => simp [enumerate,scan]
  | @insert i s hi ih =>
    rw [enumerated C T hi,enumerated C T hi,mul_sum]
    exact sum_congr rfl fun x _ => ih (fun D => F (T x ::ₘ D))

variable [DecidableEq β]

def num (i : ℕ) (a : β) : ℤ := ∑ x ∈ C i, if a = T x then 1 else 0

/-- Point one occurrence of the specified type, retaining all other selections. -/
theorem point (s : Ids) (a : β) (F : Multiset β → ℤ) :
    enumerate C T s (fun D => (D.count a : ℤ) * F D) =
      ∑ i ∈ s, num C T i a * enumerate C T (s.erase i) (fun D => F (a ::ₘ D)) := by
  induction s using Finset.induction_on generalizing F with
  | empty => simp [enumerate,scan]
  | @insert i s hi ih =>
    rw [enumerated C T hi,sum_insert hi,erase_insert hi]
    have split (x : α) :
        enumerate C T s (fun D => ((T x ::ₘ D).count a : ℤ) * F (T x ::ₘ D)) =
        (if a = T x then 1 else 0) * enumerate C T s (fun D => F (a ::ₘ D)) +
          ∑ j ∈ s, num C T j a * enumerate C T (s.erase j) (fun D => F (a ::ₘ T x ::ₘ D)) := by
      rw [← scale_test]
      have e := ih (fun D => F (T x ::ₘ D))
      simp only [Multiset.cons_swap (T x) a] at e
      rw [← e,← add_test]
      congr 1; funext D
      by_cases h : a = T x
      · subst a; simp; ring
      · simp [h]
    simp only [split,sum_add_distrib]
    rw [sum_comm (s:=C i) (t:=s)]
    congr 1
    · unfold num; rw [sum_mul]
    apply sum_congr rfl
    intro j hj
    have ne : i ≠ j := by intro h; exact hi (h ▸ hj)
    rw [erase_insert_of_ne ne,enumerated C T (fun h => hi (mem_of_mem_erase h)),mul_sum]

noncomputable def freq (s : Ids) (D : Multiset β) : ℤ :=
  enumerate C T s (fun E => if E = D then 1 else 0)

theorem freq_step (s : Ids) (a : β) (D : Multiset β) :
    (((D.count a:ℤ)+1) * freq C T s (a ::ₘ D)) =
      ∑ i ∈ s, num C T i a * freq C T (s.erase i) D := by
  have h := point C T s a (fun E => if E = a ::ₘ D then 1 else 0)
  simp only [Multiset.cons_inj_right] at h
  unfold freq
  rw [← h,← scale_test]; congr 1; funext E
  split
  · subst E; simp
  · simp

def adjust (tag : α → β) (w : α → ℤ) : List α → ℤ
  | [] => 1
  | p :: l => w p * ((((l.map tag : List β) : Multiset β).count (tag p) : ℤ)+1) *
      adjust tag w l

theorem adjust_pos (w : α → ℤ) (hw : ∀ p, 0 < w p) (l : List α) :
    0 < adjust T w l := by
  induction l with
  | nil => simp [adjust]
  | cons p l ih =>
    rw [adjust]; exact mul_pos (mul_pos (hw p) (by positivity)) ih

theorem convert_count {γ δ : Type} (X : ℕ → γ) (slot : δ → Test γ)
    (code : δ → β) (w : δ → ℤ)
    (rel : ∀ i a, (slot a).f (X i) = w a * num C T i (code a))
    (s : Ids) (l : List δ) (hn : s.card = l.length) :
    inj X s (l.map slot) = adjust code w l * freq C T s (l.map code) := by
  induction l generalizing s with
  | nil =>
    have z : s = ∅ := card_eq_zero.mp hn
    simp [z,inj,adjust,freq,enumerate,scan]
  | cons p l ih =>
    simp only [List.map_cons, inj,adjust]
    rw [show ((code p :: l.map code : List β) : Multiset β) = code p ::ₘ (l.map code : Multiset β) from rfl]
    rw [mul_right_comm, mul_assoc (w p), freq_step C T s (code p) (l.map code),mul_sum,sum_mul]
    apply sum_congr rfl
    intro i hi; rw [rel,ih _ (by rw [card_erase_of_mem hi,hn]; simp)]; ring

end Ultra.Cards
