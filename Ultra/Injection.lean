module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Ultra
open Finset
abbrev Ids := Finset ℕ
variable {A : Type}

structure Test (A : Type) where
  w : ℕ
  f : A → ℤ

def wt (l : List (Test A)) := (l.map Test.w).sum

@[simp] theorem wt_cons (a : Test A) (l) : wt (a :: l) = a.w + wt l := by simp [wt]

def one (s : Ids) (X : ℕ → A) (f : A → ℤ) := ∑ i ∈ s, f (X i)

/-- Assign ordered slots to pairwise distinct rows of the host. -/
def inj (X : ℕ → A) (s : Ids) : List (Test A) → ℤ
  | [] => 1
  | a :: l => ∑ i ∈ s, a.f (X i) * inj X (s.erase i) l

def fuse (a b : Test A) : Test A := ⟨a.w+b.w, fun x => a.f x * b.f x⟩

def replaceOne (a : Test A) : List (Test A) → List (List (Test A))
  | [] => []
  | b :: l => (fuse a b :: l) :: (replaceOne a l).map (b :: ·)

theorem swap_slots (X : ℕ → A) (s : Ids) (a b : Test A) (l) :
    inj X s (a :: b :: l) = inj X s (b :: a :: l) := by
  have E : ∀ (i : ℕ) (f : ℕ → ℤ), (∑ j ∈ s.erase i, f j) =
      ∑ j ∈ s, if j = i then 0 else f j := by
    intro i f
    rw [← Finset.filter_ne', sum_filter]; simp
  simp only [inj, mul_sum, E]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : i = j
  · simp [h]
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), erase_right_comm (a := j) (b := i)]
    ring

theorem exchange (s : Ids) (l : List A) (f : ℕ → A → ℤ) :
    (∑ i ∈ s, (l.map (f i)).sum) = (l.map fun a => ∑ i ∈ s, f i a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

theorem extend (X : ℕ → A) (s : Ids) (a : Test A) (l) :
    one s X a.f * inj X s l =
    inj X s (a :: l) + ((replaceOne a l).map (inj X s)).sum := by
  induction l generalizing s with
  | nil => simp [inj, replaceOne, one]
  | cons b l ih =>
    rw [swap_slots, replaceOne, List.map_cons, List.sum_cons, List.map_map]
    simp only [Function.comp_def]
    rw [inj, inj, inj]
    change _ = _ + (_ + ((replaceOne a l).map (fun r => ∑ i ∈ s, b.f (X i) * inj X (s.erase i) r)).sum)
    let F := fun i (r : List (Test A)) => b.f (X i) * inj X (s.erase i) r
    rw [← exchange s _ F, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have eq := ih (s.erase i)
    unfold one at eq ⊢
    rw [sum_erase_eq_sub hi] at eq
    dsimp [F, fuse]
    rw [List.sum_map_mul_left]
    linear_combination b.f (X i) * eq

theorem replace_spec {P : Test A → Prop} (hp : ∀ a b, P a → P b → P (fuse a b))
    (a : Test A) (ha : P a) (l : List (Test A)) (hl : ∀ b ∈ l, P b)
    (r : List (Test A)) (hr : r ∈ replaceOne a l) :
    r.length = l.length ∧ wt r = a.w + wt l ∧ ∀ b ∈ r, P b := by
  induction l generalizing r with
  | nil => simp [replaceOne] at hr
  | cons b l ih =>
    simp only [replaceOne, List.mem_cons, List.mem_map] at hr
    have pb := hl b (by simp)
    have pl : ∀ c ∈ l, P c := fun c h => hl c (by simp [h])
    rcases hr with rfl | ⟨r,h,rfl⟩
    · simp [fuse, Nat.add_assoc]
      exact ⟨hp a b ha pb,pl⟩
    · obtain ⟨e,w,p⟩ := ih pl r h
      simp [e,w,pb, Nat.add_left_comm]
      exact p

theorem transfer {P : Test A → Prop} (hp : ∀ a b, P a → P b → P (fuse a b))
    {s t : Ids} {X Y : ℕ → A} {k : ℕ}
    (eq : ∀ a, P a → a.w ≤ k → one s X a.f = one t Y a.f)
    (l : List (Test A)) (hl : ∀ b ∈ l, P b) (hw : wt l ≤ k) :
    inj X s l = inj Y t l := by
  generalize hn : l.length = n
  induction n using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    subst n
    cases l with
    | nil => rfl
    | cons a l =>
      have ha := hl a (by simp)
      have pl : ∀ b ∈ l, P b := fun b h => hl b (by simp [h])
      rw [wt_cons] at hw
      have g := extend X s a l
      rw [eq a ha (by omega), ih l.length (by simp) l pl (by omega) rfl, extend Y] at g
      have e : (replaceOne a l).map (inj X s) = (replaceOne a l).map (inj Y t) := by
        apply List.map_congr_left
        intro r hr
        obtain ⟨le,we,pr⟩ := replace_spec hp a ha l pl r hr
        exact ih r.length (by simp [le]) r pr (by omega) rfl
      rw [e] at g
      exact (add_right_cancel g).symm

end Ultra
