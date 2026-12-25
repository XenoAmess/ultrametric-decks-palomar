module

public import Ultra.Top
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace Ultra
open Finset

def row3 (a b c : Ball) (d i : ℕ) : Ball :=
  let q := if i = 0 then a else if i = 1 then b else c
  ⟨q.x + d,q.y + d,q.z + d⟩

def A := row3 ⟨1,65,90⟩ ⟨19,35,102⟩ ⟨28,59,69⟩
def B := row3 ⟨14,39,103⟩ ⟨2,69,85⟩ ⟨35,45,76⟩
def C := row3 ⟨26,88,295⟩ ⟨21,108,280⟩ ⟨1,194,214⟩
def D := row3 ⟨40,71,298⟩ ⟨10,126,273⟩ ⟨4,176,229⟩
def E := row3 ⟨4,211,273⟩ ⟨19,191,278⟩ ⟨85,105,298⟩
def F := row3 ⟨1,228,259⟩ ⟨26,173,289⟩ ⟨70,123,295⟩
def G := row3 ⟨2,9,16⟩ ⟨2,9,16⟩ ⟨2,9,16⟩
def H := row3 ⟨1,12,14⟩ ⟨4,6,17⟩ ⟨4,6,17⟩

def sharp (b m k : ℕ) (X Y : Host) :=
  good (range b) X m ∧ good (range b) Y m ∧
  Deck (range b) (range b) X Y (k-1) ∧ ¬ Deck (range b) (range b) X Y k

theorem iso_deck {s t : Ids} {X Y : Host} {m : ℕ}
    (hx : good s X m) (hy : good t Y m) (e : Iso s t X Y) (k : ℕ) : Deck s t X Y k :=
  moments_deck hx hy (local_moments (fun z j _ => local_eq (e z) j))

theorem sharp_ne {b m k : ℕ} {X Y : Host} (h : sharp b m k X Y) :
    ¬ Iso (range b) (range b) X Y := fun e =>
  h.2.2.2 (iso_deck h.1 h.2.1 e k)

def witness (m : ℕ) (X Y : Host) :=
  sharp 3 m 7 X Y ∧ (∀ z, ¬ constantU (range 3) X z) ∧
  (∀ z, ¬ constantU (range 3) Y z)

theorem test_three {m : ℕ} {X Y : Host} (hm : 3 ≤ m)
    (hx : good (range 3) X m) (hy : good (range 3) Y m)
    (dx : U (X 0) ≠ U (X 1)) (dy : U (Y 0) ≠ U (Y 1))
    (e : Moments (range 3) (range 3) X Y 6)
    (f : one (range 3) X (term 2 1) ≠ one (range 3) Y (term 2 1)) :
    witness m X Y := by
  refine ⟨⟨hx,hy,moments_deck hx hy e,fun h =>
    f ((deck_iff hx hy rfl (by rw [card_range]; omega)).mp h 2 1 (by decide))⟩,?_,?_⟩
  · intro z hz
    exact dx ((hz 0 (by decide)).trans (hz 1 (by decide)).symm)
  · intro z hz
    exact dy ((hz 0 (by decide)).trans (hz 1 (by decide)).symm)

set_option maxHeartbeats 3000000
theorem first (d : ℕ) : witness (156+3*d) (A d) (B d) := by
  apply test_three (by omega)
  · intro i hi; simp at hi; interval_cases i <;> simp [A,row3,Ball.valid,Ball.size] <;> omega
  · intro i hi; simp at hi; interval_cases i <;> simp [B,row3,Ball.valid,Ball.size] <;> omega
  · simp [U,Ball.u,A,row3]; intro h; linarith
  · simp [U,Ball.u,B,row3]; intro h; linarith
  · intro i j h
    have hi : i ≤ 3 := by omega
    have hj : j ≤ 2 := by omega
    interval_cases j <;> interval_cases i <;> try omega
    all_goals simp [one,sum_range_succ,term,U,V,Ball.u,Ball.v,A,B,row3]
    all_goals ring
  · simp [one,sum_range_succ,term,U,V,Ball.u,Ball.v,A,B,row3]
    intro h; linarith

theorem second (d : ℕ) : witness (409+3*d) (C d) (D d) := by
  apply test_three (by omega)
  · intro i hi; simp at hi; interval_cases i <;> simp [C,row3,Ball.valid,Ball.size] <;> omega
  · intro i hi; simp at hi; interval_cases i <;> simp [D,row3,Ball.valid,Ball.size] <;> omega
  · simp [U,Ball.u,C,row3]; intro h; linarith
  · simp [U,Ball.u,D,row3]; intro h; linarith
  · intro i j h
    have hi : i ≤ 3 := by omega
    have hj : j ≤ 2 := by omega
    interval_cases j <;> interval_cases i <;> try omega
    all_goals simp [one,sum_range_succ,term,U,V,Ball.u,Ball.v,C,D,row3]
    all_goals ring
  · simp [one,sum_range_succ,term,U,V,Ball.u,Ball.v,C,D,row3]
    intro h; linarith

theorem third (d : ℕ) : witness (488+3*d) (E d) (F d) := by
  apply test_three (by omega)
  · intro i hi; simp at hi; interval_cases i <;> simp [E,row3,Ball.valid,Ball.size] <;> omega
  · intro i hi; simp at hi; interval_cases i <;> simp [F,row3,Ball.valid,Ball.size] <;> omega
  · simp [U,Ball.u,E,row3]; intro h; linarith
  · simp [U,Ball.u,F,row3]; intro h; linarith
  · intro i j h
    have hi : i ≤ 3 := by omega
    have hj : j ≤ 2 := by omega
    interval_cases j <;> interval_cases i <;> try omega
    all_goals simp [one,sum_range_succ,term,U,V,Ball.u,Ball.v,E,F,row3]
    all_goals ring
  · simp [one,sum_range_succ,term,U,V,Ball.u,Ball.v,E,F,row3]
    intro h; linarith

theorem all_large (m : ℕ) (hm : 486 ≤ m) : ∃ X Y, witness m X Y := by
  rcases (show m%3 = 0 ∨ m%3 = 1 ∨ m%3 = 2 by omega) with h | h | h
  · let d := (m-156)/3
    have e : m = 156+3*d := by dsimp [d]; omega
    exact ⟨_,_,e.symm ▸ first d⟩
  · let d := (m-409)/3
    have e : m = 409+3*d := by dsimp [d]; omega
    exact ⟨_,_,e.symm ▸ second d⟩
  · let d := (m-488)/3
    have e : m = 488+3*d := by dsimp [d]; omega
    exact ⟨_,_,e.symm ▸ third d⟩

theorem two (d : ℕ) : sharp 2 (27+3*d) 6 (G d) (H d) := by
  have hx : good (range 2) (G d) (27+3*d) := by
    intro i hi; simp at hi; interval_cases i <;> simp [G,row3,Ball.valid,Ball.size] <;> omega
  have hy : good (range 2) (H d) (27+3*d) := by
    intro i hi; simp at hi; interval_cases i <;> simp [H,row3,Ball.valid,Ball.size] <;> omega
  refine ⟨hx,hy,moments_deck hx hy ?_,?_⟩
  · intro i j h
    have hi : i ≤ 2 := by omega
    have hj : j ≤ 1 := by omega
    interval_cases j <;> interval_cases i <;> try omega
    all_goals simp [one,sum_range_succ,term,U,V,Ball.u,Ball.v,G,H,row3]
    all_goals ring
  · intro h
    have p := (deck_iff hx hy rfl (by rw [card_range]; omega)).mp h 0 2 (by decide)
    simp [one,sum_range_succ,term,U,V,Ball.u,Ball.v,G,H,row3] at p
    linarith

end Ultra
