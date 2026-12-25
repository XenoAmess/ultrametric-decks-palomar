module

public import Ultra.Mixed

@[expose] public section
namespace Ultra
open Finset

def leftSix (t : ℕ) := row3 ⟨1,4,4+t⟩ ⟨2,2,5+t⟩ ⟨3,3,3+t⟩ 0
def rightSix (t : ℕ) := row3 ⟨1,3,5+t⟩ ⟨2,3,4+t⟩ ⟨2,4,3+t⟩ 0

def varying (m k : ℕ) (X Y : Host) :=
  sharp 3 m k X Y ∧ (∀ z, ¬ constantU (range 3) X z) ∧
    (∀ z, ¬ constantU (range 3) Y z)

theorem sharp_six (t : ℕ) : ∃ X Y, varying (9+t) 6 X Y := by
  let X := leftSix t
  let Y := fun i => norm (rightSix t i)
  have hx : good (range 3) X (9+t) := by
    intro i hi; simp at hi; interval_cases i <;> simp [X,leftSix,row3,Ball.valid,Ball.size] <;> omega
  have hy : good (range 3) Y (9+t) := by
    intro i hi
    have h : (rightSix t i).size = 9+t := by
      simp at hi; interval_cases i <;> simp [rightSix,row3,Ball.size] <;> omega
    rw [← h]; apply norm_valid
    simp at hi; interval_cases i <;> simp [rightSix,row3]
  have eq (i j : ℕ) : one (range 3) Y (term i j) = one (range 3) (rightSix t) (term i j) := by
    apply sum_congr rfl
    intro a _
    unfold Y norm
    split_ifs <;> simp [term,U,V,Ball.u,Ball.v] <;> ring
  have h : Moments (range 3) (range 3) X Y 5 := by
    intro i j e; rw [eq]
    have hi : i ≤ 2 := by omega
    have hj : j ≤ 1 := by omega
    interval_cases j <;> interval_cases i <;> try omega
    all_goals simp [one,sum_range_succ,term,U,V,Ball.u,Ball.v,X,leftSix,rightSix,row3]
    all_goals ring
  have xnc : ∀ z, ¬ constantU (range 3) X z := by
    intro z e
    have a := (e 0 (by decide)).trans (e 2 (by decide)).symm
    simp [X,leftSix,row3,U,Ball.u] at a; omega
  have ync : ∀ z, ¬ constantU (range 3) Y z := by
    intro z e
    have a := (e 0 (by decide)).trans (e 1 (by decide)).symm
    simp [Y,rightSix,row3,U,Ball.u,norm,show 3 ≤ 4 + t by omega,show 3 ≤ 5 + t by omega] at a
    omega
  refine ⟨X,Y,⟨hx,hy,moments_deck hx hy h,?_⟩,xnc,ync⟩
  intro deck
  have p := (deck_iff hx hy rfl (by rw [card_range];omega : 6 ≤ _)).mp deck 0 2 (by decide)
  rw [eq] at p
  have form : one (range 3) X (term 0 2) - one (range 3) (rightSix t) (term 0 2) =
      4*((t:ℤ)+1)*(t+2) := by
    simp [one,sum_range_succ,term,U,V,Ball.u,Ball.v,X,leftSix,rightSix,row3]; ring
  rw [p,sub_self] at form
  have : 0 < (4:ℤ)*((t:ℤ)+1)*(t+2) := by positivity
  omega

theorem lower_six (t : ℕ) : ¬ Recovers 3 (9+t) 5 := by
  obtain ⟨X,Y,h,_,_⟩ := sharp_six t
  exact fun r => sharp_ne h (r (card_range _) (card_range _) h.1 h.2.1 h.2.2.1)

theorem six_exact {m : ℕ} (hm : 9 ≤ m) (h : Sieve.NoMix m) (l : LocalFree 3 m 2) :
    Minimum 3 m 6 := by
  apply minimum_of_pred (by decide) (by omega) (Sieve.six_suffices (by omega) h l)
  have p := lower_six (m-9)
  rwa [Nat.add_sub_of_le hm] at p

end Ultra
