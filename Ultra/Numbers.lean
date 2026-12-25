module

public import Ultra.Enumeration
public import Ultra.Move

@[expose] public section

namespace Ultra
open Finset Cards

theorem cubic (a : Ball) (x : ℤ) :
    x^3-a.size*x^2+U a*x-V a = (x-a.x)*(x-a.y)*(x-a.z) := by
  simp [Ball.size,U,V,Ball.u,Ball.v]; ring

theorem translate (a : Ball) (d : ℕ) :
    (plus d a).size = a.size + 3*d ∧ U (plus d a) = U a + 2*a.size*d + 3*(d:ℤ)^2 ∧
    V (plus d a) = V a + d*U a + a.size*(d:ℤ)^2 + (d:ℤ)^3 := by
  simp [plus,Ball.size,U,V,Ball.u,Ball.v]; refine ⟨?_,?_,?_⟩ <;> ring

def reflect (n : ℕ) (a : Ball) : Ball := ⟨n-a.z,n-a.y,n-a.x⟩

theorem reflection {a : Ball} {m n : ℕ} (h : a.valid m) (z : a.z < n) :
    (reflect n a).valid (3*n-m) ∧
    U (reflect n a) = U a - 2*(n:ℤ)*m + 3*(n:ℤ)^2 ∧
    V (reflect n a) = -V a + (n:ℤ)*U a - (n:ℤ)^2*m + (n:ℤ)^3 := by
  obtain ⟨_,_,_,rfl⟩ := h
  refine ⟨by simp only [reflect,Ball.valid,Ball.size];omega,?_⟩
  simp [reflect,U,V,Ball.size,Ball.u,Ball.v,Nat.cast_sub (by omega : a.x ≤ n),
    Nat.cast_sub (by omega : a.y ≤ n),Nat.cast_sub z.le]
  constructor <;> ring

theorem changeKey (m d q x y : ℤ) :
    let s := d*q+m*d^2+d^3
    let r := 2*m*d+3*d^2
    ((x+s)-(y+s),(q+r)*((x+s)-(y+s)),(x+s)^2-(y+s)^2) =
    (x-y,q*(x-y)+r*(x-y),x^2-y^2+2*d*(q*(x-y))+2*(m*d^2+d^3)*(x-y)) := by
  dsimp; congr 1 <;> first | ring1 | (congr 1 <;> ring)

theorem rawSix (t : ℕ) :
    one (range 3) (leftSix t) (term 0 2) - one (range 3) (rightSix t) (term 0 2) =
      4*((t:ℤ)+1)*(t+2) ∧ 0 < 4*((t:ℤ)+1)*(t+2) ∧
    U (leftSix t 2) - U (leftSix t 0) = t+3 ∧
    U (rightSix t 1) - U (rightSix t 0) = t+3 := by
  refine ⟨?_,by positivity,?_,?_⟩
  all_goals simp [one,sum_range_succ,term,U,V,Ball.u,Ball.v,leftSix,rightSix,row3]; ring

def pairData (X Y : Host) (i : ℕ) :=
  (U (X i), U (Y i), V (X i)-V (Y i))

theorem seedData :
    (List.range 3).map (pairData (A 0) (B 0)) =
      [(6005,6005,-50388),(6173,6173,56100),(7655,7655,-5712)] ∧
    (List.range 3).map (pairData (C 0) (D 0)) =
      [(35918,35918,-171360),(38388,38388,291060),(41924,41924,-119700)] ∧
    (List.range 3).map (reflect 299 ∘ C 0) = (List.range 3).map (E 0) ∧
    (List.range 3).map (reflect 299 ∘ D 0) = (List.range 3).map (F 0) ∧
    (List.range 2).map (fun i => (U (G 0 i),V (G 0 i),U (H 0 i),V (H 0 i))) =
      [(194,288,194,168),(194,288,194,408)] := by decide +kernel

def sevenCard : List Ball := [⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,1⟩]
def singleSum (X : Host) := V (X 0)*U (X 1)*U (X 2) +
    V (X 1)*U (X 0)*U (X 2) + V (X 2)*U (X 0)*U (X 1)

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
theorem sevenCount :
    cost sevenCard = 7 ∧ frequency (range 3) (A 0) sevenCard = 7619871619620 ∧
    frequency (range 3) (B 0) sevenCard = 7633839173220 ∧
    singleSum (A 0) = 7619871619620 ∧ singleSum (B 0) = 7633839173220 := by
  have fac : adjust profile rowFactor sevenCard = 48 := by decide +kernel
  have x := double_count (range 3) (A 0) sevenCard (by decide)
  have y := double_count (range 3) (B 0) sevenCard (by decide)
  rw [fac,show count (range 3) (A 0) sevenCard = 48*7619871619620 by decide +kernel] at x
  rw [fac,show count (range 3) (B 0) sevenCard = 48*7633839173220 by decide +kernel] at y
  exact ⟨by decide +kernel,by omega,by omega,by decide +kernel,by decide +kernel⟩

theorem opening : ¬ Iso (range 3) (range 3) (A 0) (B 0) ∧
    Subsets (range 3) (range 3) (A 0) (B 0) 6 ∧ ¬ Subsets (range 3) (range 3) (A 0) (B 0) 7 ∧
    Subsets (range 3) (range 3) (A 1) (B 1) 6 := by
  simp only [subsets_iff rfl]
  exact ⟨sharp_ne (first 0).1,(first 0).1.2.2.1,(first 0).1.2.2.2,(first 1).1.2.2.1⟩

theorem example5 : Moments (range 3) (range 3)
    (row3 ⟨1,1,3⟩ ⟨1,1,3⟩ ⟨1,2,2⟩ 0) (row3 ⟨1,1,3⟩ ⟨1,1,3⟩ ⟨1,1,3⟩ 0) 1 ∧
    one (range 3) (row3 ⟨1,1,3⟩ ⟨1,1,3⟩ ⟨1,2,2⟩ 0) (term 1 0) ≠
    one (range 3) (row3 ⟨1,1,3⟩ ⟨1,1,3⟩ ⟨1,1,3⟩ 0) (term 1 0) := by
  refine ⟨?_, by decide +kernel⟩
  intro i j w
  have hh : i ≤ 0 := by omega
  have hk : j ≤ 0 := by omega
  interval_cases i; interval_cases j; decide +kernel

theorem example6 : Moments (range 3) (range 3)
    (row3 ⟨1,2,3⟩ ⟨1,2,3⟩ ⟨1,2,3⟩ 0) (row3 ⟨1,1,4⟩ ⟨2,2,2⟩ ⟨2,2,2⟩ 0) 2 ∧
    one (range 3) (row3 ⟨1,2,3⟩ ⟨1,2,3⟩ ⟨1,2,3⟩ 0) (term 0 1) ≠
    one (range 3) (row3 ⟨1,1,4⟩ ⟨2,2,2⟩ ⟨2,2,2⟩ 0) (term 0 1) := by
  refine ⟨?_, by decide +kernel⟩
  intro i j w
  have hh : i ≤ 1 := by omega
  have hk : j ≤ 0 := by omega
  interval_cases i <;> interval_cases j
  all_goals first | omega | decide +kernel

theorem example7 : Moments (range 3) (range 3)
    (row3 ⟨1,1,5⟩ ⟨1,3,3⟩ ⟨1,3,3⟩ 0) (row3 ⟨1,1,5⟩ ⟨1,2,4⟩ ⟨2,2,3⟩ 0) 2 ∧
    one (range 3) (row3 ⟨1,1,5⟩ ⟨1,3,3⟩ ⟨1,3,3⟩ 0) (term 0 1) ≠
    one (range 3) (row3 ⟨1,1,5⟩ ⟨1,2,4⟩ ⟨2,2,3⟩ 0) (term 0 1) := by
  refine ⟨?_, by decide +kernel⟩
  intro i j w
  have hh : i ≤ 1 := by omega
  have hk : j ≤ 0 := by omega
  interval_cases i <;> interval_cases j
  all_goals first | omega | decide +kernel

theorem example8 : Moments (range 3) (range 3)
    (row3 ⟨1,2,5⟩ ⟨1,2,5⟩ ⟨1,2,5⟩ 0) (row3 ⟨1,1,6⟩ ⟨1,3,4⟩ ⟨1,3,4⟩ 0) 3 ∧
    one (range 3) (row3 ⟨1,2,5⟩ ⟨1,2,5⟩ ⟨1,2,5⟩ 0) (term 2 0) ≠
    one (range 3) (row3 ⟨1,1,6⟩ ⟨1,3,4⟩ ⟨1,3,4⟩ 0) (term 2 0) := by
  refine ⟨?_, by decide +kernel⟩
  intro i j w
  have hh : i ≤ 1 := by omega
  have hk : j ≤ 1 := by omega
  interval_cases i <;> interval_cases j
  all_goals first | omega | decide +kernel
end Ultra
