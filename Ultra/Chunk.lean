module

public import Ultra.Check

@[expose] public section
namespace Ultra.Check

theorem glue {u : ℕ} {vs : List ℕ} {l r : Tree} (a : safe vs = true)
    (b : sound l = true) (c : sound r = true) : sound (.node u vs l r) = true := by
  simp [sound,a,b,c]

def row (m : ℕ) (T : Tree) (x : ℕ) :=
  (List.range ((m-x)/2+1)).all fun y =>
    if 0 < x ∧ x ≤ y then
      let a : Ball := ⟨x,y,m-x-y⟩
      (lookup T a.u).contains a.v
    else true

def seg (m : ℕ) (T : Tree) (l r : ℕ) := ∀ x, l ≤ x → x < r → row m T x = true
theorem segment {m : ℕ} {T : Tree} {l r : ℕ}
    (h : (List.range' l (r-l)).all (row m T) = true) : seg m T l r := by
  intro x xl xr
  apply List.all_eq_true.mp h
  rw [List.mem_range']
  exact ⟨x-l,by omega,by omega⟩

theorem combine {m : ℕ} {T : Tree} {l d r : ℕ}
    (a : seg m T l d) (b : seg m T d r) : seg m T l r := by
  intro x xl xr
  rcases lt_or_ge x d with h|h
  · exact a _ xl h
  · exact b _ h xr

theorem finish {m : ℕ} {T : Tree} (h : seg m T 0 (m/3+1)) : cover m T = true := by
  apply List.all_eq_true.mpr
  intro x hx; exact h x (by omega) (List.mem_range.mp hx)

end Ultra.Check
