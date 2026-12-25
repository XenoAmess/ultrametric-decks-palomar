module

public import Ultra.Tiny

@[expose] public section
namespace Ultra
open Finset

def dilate (n : ℕ) (a : Ball) : Ball := ⟨n*a.x,n*a.y,n*a.z⟩

theorem unscale {m n b j : ℕ} (hn : 0 < n) (l : LocalFree b (n*m) j) :
    LocalFree b m j := by
  intro s t X Y z es et hx hy ux uy h
  have pos : (n : ℤ)^3 ≠ 0 := by positivity
  have scaled {r : Ids} {Z : Host} (g : good r Z m) (u : constantU r Z z) :
      good r (dilate n ∘ Z) (n*m) ∧ constantU r (dilate n ∘ Z) ((n:ℤ)^2*z) := by
    constructor
    · intro i hi
      obtain ⟨p,q,w,f⟩ := g i hi
      refine ⟨Nat.mul_pos hn p,Nat.mul_le_mul_left _ q,Nat.mul_le_mul_left _ w,?_⟩
      rw [← f]; simp [Ball.size,dilate,mul_add]
    · intro i hi; rw [← u i hi]; simp [U,dilate,Ball.u]; ring
  have eq (Z : Host) (i : ℕ) :
      values (dilate n ∘ Z) i = (n:ℤ)^3 * values Z i := by
    simp [values,V,dilate,Ball.v]; ring
  have h' : Powers s t (values (dilate n ∘ X)) (values (dilate n ∘ Y)) j := by
    intro i hi
    simp only [eq,mul_pow,← mul_sum,h i hi]
  have z' := l es et (scaled hx ux).1 (scaled hy uy).1 (scaled hx ux).2 (scaled hy uy).2 h'
  funext v
  have f (S : Ids) (Z : Host) : hist S (values (dilate n ∘ Z)) ((n:ℤ)^3*v) =
      hist S (values Z) v := by
    unfold hist; congr 1; apply filter_congr; intro i _; rw [eq,mul_right_inj' pos]
  rw [← f s X,← f t Y,z']

def Nine (m : ℕ) := ¬ LocalFree 3 m 2

theorem propagate {m : ℕ} (h : Nine m) (n d : ℕ) (hn : 0 < n) :
    Nine (n*m+3*d) := fun l => h (unscale hn (move d l))

theorem spread {m : ℕ} (h : Nine m) (hm : m%3 ≠ 0) {a : ℕ} (ha : 3*m ≤ a) :
    Nine a := by
  rcases (show a%3 = m%3 ∨ a%3 = 2*m%3 ∨ a%3 = 0 by omega) with e|e|e
  · have f := propagate h 1 ((a-m)/3) (by decide)
    rwa [show 1*m+3*((a-m)/3)=a by omega] at f
  · have f := propagate h 2 ((a-2*m)/3) (by decide)
    rwa [show 2*m+3*((a-2*m)/3)=a by omega] at f
  · have f := propagate h 3 ((a-3*m)/3) (by decide)
    rwa [show 3*m+3*((a-3*m)/3)=a by omega] at f

end Ultra
