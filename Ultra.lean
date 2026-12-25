module

public import Ultra.Exact
public import Ultra.Geometry
public import Ultra.Endpoints
public import Ultra.Workload
public import Ultra.Boundary
public import Ultra.Minimum
public import Ultra.B153
public import Ultra.B406
public import Ultra.B485
public import Ultra.Move
public import Ultra.Table510
public import Ultra.Table511
public import Ultra.Table512

@[expose] public section

namespace Ultra
open Check

theorem local_range {m : ℕ} (hm : m ≤ 512) : LocalFree 3 m 2 := by
  rcases (show m%3 = 0 ∨ m%3 = 1 ∨ m%3 = 2 by omega) with h|h|h
  · apply move ((510-m)/3)
    rw [show m+3*((510-m)/3)=510 by omega]; exact local510
  · apply move ((511-m)/3)
    rw [show m+3*((511-m)/3)=511 by omega]; exact local511
  · apply move ((512-m)/3)
    rw [show m+3*((512-m)/3)=512 by omega]; exact local512

theorem exact_range {m : ℕ} (hm : m ≤ 512)
    (lo : (m%3 = 0 ∧ 156 ≤ m) ∨ (m%3 = 1 ∧ 409 ≤ m) ∨ (m%3 = 2 ∧ 488 ≤ m)) :
    Minimum 3 m 7 := by
  rcases lo with h|h|h
  · let d := (m-156)/3
    have e : m = 156+3*d := by dsimp [d]; omega
    rw [e]
    exact exact_of_local (by omega) (local_range (by omega)) (first d)
  · let d := (m-409)/3
    have e : m = 409+3*d := by dsimp [d]; omega
    rw [e]
    exact exact_of_local (by omega) (local_range (by omega)) (second d)
  · let d := (m-488)/3
    have e : m = 488+3*d := by dsimp [d]; omega
    rw [e]
    exact exact_of_local (by omega) (local_range (by omega)) (third d)

def start (m : ℕ) := if m%3 = 0 then 156 else if m%3 = 1 then 409 else 488

theorem before {m : ℕ} (hm : 9 ≤ m) (lt : m < start m) : Minimum 3 m 6 := by
  unfold start at lt
  apply six_exact hm _ (local_range (by split_ifs at lt <;> omega))
  split_ifs at lt
  · apply Sieve.down ((153-m)/3)
    rw [show m+3*((153-m)/3) = 153 by omega]; exact Sieve.boundary153
  · apply Sieve.down ((406-m)/3)
    rw [show m+3*((406-m)/3) = 406 by omega]; exact Sieve.boundary406
  · apply Sieve.down ((485-m)/3)
    rw [show m+3*((485-m)/3) = 485 by omega]; exact Sieve.boundary485

theorem after {m : ℕ} (h : start m ≤ m) :
    (LocalFree 3 m 2 ∧ Minimum 3 m 7) ∨ (Nine m ∧ Minimum 3 m 9) := by
  by_cases lo : m ≤ 512
  · left
    refine ⟨local_range lo,exact_range lo ?_⟩
    unfold start at h; split_ifs at h <;> omega
  · exact three_exact (by omega)

def threshold (m : ℕ) :=
  if m ≤ 4 then 1 else if m = 5 then 2 else if m ≤ 7 then 3 else if m = 8 then 4
  else if m < start m then 6 else 7

theorem classification {m : ℕ} (hm : 3 ≤ m) (hi : m ≤ 512) :
    Minimum 3 m (threshold m) := by
  unfold threshold
  split_ifs with e f g i h
  · exact tiny_one hm e
  · subst m; exact tiny5
  · rcases (show m=6 ∨ m=7 by omega) with rfl|rfl
    · exact tiny6
    · exact tiny7
  · subst m; exact tiny8
  · exact before (by omega) h
  · apply exact_range hi
    unfold start at h; split_ifs at h <;> omega

theorem nine_iff {m : ℕ} (hm : 3 ≤ m) : Minimum 3 m 9 ↔ Nine m := by
  constructor
  · intro h p
    exact h.2.2.2 7 (by decide) (by decide)
      ((local_criterion (by decide : 2*3+1 ≤ 7) (by omega : 7 ≤ 3*m)).mpr p)
  · intro hn
    rcases three_exact (show 486 ≤ m by
      by_contra! lt; exact hn (local_range (by omega))) with a|a
    · exact (hn a.1).elim
    · exact a.2

theorem eventual :
    (∀ m : ℕ, 486 ≤ m → Minimum 3 m 7) ∨
    (∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      ((m%3 = 0 → Minimum 3 m 9) ∧ (m%3 ≠ 0 → Minimum 3 m 7))) ∨
    (∃ M : ℕ, ∀ m : ℕ, M ≤ m → Minimum 3 m 9) := by
  by_cases all : ∃ a, Nine a ∧ a%3 ≠ 0
  · obtain ⟨a,f,g⟩ := all
    exact .inr (.inr ⟨3*a+3,fun m hm => (nine_iff (by omega)).mpr (spread f g (by omega))⟩)
  by_cases one : ∃ a, Nine a
  · obtain ⟨a,f⟩ := one
    have z : a%3 = 0 := by by_contra ne; exact all ⟨a,f,ne⟩
    refine .inr (.inl ⟨a+486,fun m hm => ⟨fun e => ?_,fun e => ?_⟩⟩)
    · apply (nine_iff (by omega)).mpr
      have t := propagate f 1 ((m-a)/3) (by decide)
      rwa [show 1*a+3*((m-a)/3)=m by omega] at t
    · rcases three_exact (show 486 ≤ m by omega) with h|h
      · exact h.2
      · exact (all ⟨m,h.1,e⟩).elim
  · left; intro m hm
    rcases three_exact hm with h|h
    · exact h.2
    · exact (one ⟨m,h.1⟩).elim


theorem varying_threshold {m : ℕ} (hm : 9 ≤ m) :
    MinimumVarying m (if m < start m then 6 else 7) := by
  split
  · rename_i e
    have h := sharp_six (m-9)
    rw [Nat.add_sub_of_le hm] at h
    apply varying_bound (by decide) (by omega) h
    intro s t X Y es et hx hy _ _ d
    exact (before hm e).2.2.1 es et hx hy ((Cards.subsets_iff (es.trans et.symm)).mp d)
  · rename_i e
    refine varying_bound (by decide) (by omega) ?_ (varying_upper (by omega))
    unfold start at e
    split_ifs at e
    · have a := first ((m-156)/3)
      rw [show 156+3*((m-156)/3)=m by omega] at a
      exact ⟨_,_,a⟩
    · have a := second ((m-409)/3)
      rw [show 409+3*((m-409)/3)=m by omega] at a
      exact ⟨_,_,a⟩
    · have a := third ((m-488)/3)
      rw [show 488+3*((m-488)/3)=m by omega] at a
      exact ⟨_,_,a⟩

theorem six_iff {m : ℕ} (hm : 3 ≤ m) :
    MinimumSubsets 3 m 6 ↔ 9 ≤ m ∧ m < start m := by
  rw [minimum_iff]
  refine ⟨fun h => ?_,fun e => before e.1 e.2⟩
  have g : 9 ≤ m := by
    by_contra! lt
    have f := no_two_minima h (classification hm (by omega))
    unfold threshold at f; split_ifs at f <;> omega
  refine ⟨g,?_⟩
  by_contra! f
  rcases after f with e|e <;> have := no_two_minima h e.2 <;> omega

theorem all_small {m : ℕ} (hm : 3 ≤ m) (hi : m ≤ 512) :
    MinimumSubsets 3 m (threshold m) :=
  (minimum_iff _ _ _).mpr (classification hm hi)

theorem all_large_cases {m : ℕ} (h : start m ≤ m) :
    (LocalFree 3 m 2 ∧ MinimumSubsets 3 m 7) ∨ (Nine m ∧ MinimumSubsets 3 m 9) := by
  simpa only [minimum_iff] using after h

theorem nonmonotone : MinimumSubsets 3 156 7 ∧ MinimumSubsets 3 157 6 :=
  ⟨all_small (m:=156) (by decide) (by decide), all_small (m:=157) (by decide) (by decide)⟩

theorem never_five_eight {m : ℕ} (hm : 3 ≤ m) :
    ¬ MinimumSubsets 3 m 5 ∧ ¬ MinimumSubsets 3 m 8 := by
  suffices ∃ k, Minimum 3 m k ∧ k ≠ 5 ∧ k ≠ 8 by
    obtain ⟨k,h,a,b⟩ := this
    rw [minimum_iff,minimum_iff]
    exact ⟨fun f => a (no_two_minima h f), fun f => b (no_two_minima h f)⟩
  by_cases he : m ≤ 512
  · refine ⟨_,classification hm he,?_⟩
    unfold threshold; split_ifs <;> omega
  · rcases three_exact (show 486 ≤ m by omega) with h|h
    · exact ⟨_,h.2,by decide,by decide⟩
    · exact ⟨_,h.2,by decide,by decide⟩

end Ultra
