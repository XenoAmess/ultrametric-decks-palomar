module

public import Ultra.Results

@[expose] public section

namespace Ultra
open Finset

def plus (d : ℕ) (a : Ball) : Ball := ⟨a.x+d,a.y+d,a.z+d⟩

theorem move {b m r : ℕ} (d : ℕ) (h : LocalFree b (m+3*d) r) : LocalFree b m r := by
  intro s t X Y z hs ht hx hy ux uy p
  let w := z + 2*d*(m:ℤ)+3*(d:ℤ)^2
  let c := -((d:ℤ)*z + (d:ℤ)^2*m + (d:ℤ)^3)
  have go {S : Ids} {Z : Host} (g : good S Z m) (u : constantU S Z z) :
      good S (plus d ∘ Z) (m+3*d) ∧ constantU S (plus d ∘ Z) w ∧
      ∀ i ∈ S, values (plus d ∘ Z) i = values Z i - c := by
    refine ⟨?_,?_,?_⟩
    · intro i hi; have hv := g i hi
      simp [Ball.valid,Ball.size,plus] at hv ⊢; omega
    · intro i hi
      dsimp [w]; rw [← u i hi,valid_size (g i hi)]
      simp [U,Ball.u,plus]; ring
    · intro i hi
      dsimp [c]; rw [← u i hi,valid_size (g i hi)]
      simp [values,V,U,Ball.u,Ball.v,plus]; ring
  obtain ⟨gx,ax,px⟩ := go hx ux
  obtain ⟨gy,ay,py⟩ := go hy uy
  have q : Powers s t (values (plus d ∘ X)) (values (plus d ∘ Y)) r := by
    intro j hj
    exact (sum_congr rfl (fun i hi => congrArg (· ^ j) (px i hi))).trans
      ((shift p c j hj).trans (sum_congr rfl (fun i hi => congrArg (· ^ j) (py i hi).symm)))
  have e := h hs ht gx gy ax ay q
  funext v
  have eq {S : Ids} {Z : Host} (g : ∀ i ∈ S, values (plus d ∘ Z) i = values Z i - c) :
      hist S (values Z) v = hist S (values (plus d ∘ Z)) (v-c) := by
    unfold hist; congr 1; apply filter_congr; intro i hi; rw [g i hi]; omega
  rw [eq px,eq py,e]

theorem exact_of_local {m : ℕ} {X Y : Host} (hm : 3 ≤ m) (l : LocalFree 3 m 2)
    (e : witness m X Y) : Minimum 3 m 7 := by
  apply minimum_of_pred (by decide) (by omega)
    ((local_criterion (by decide : 2*3+1 ≤ 7) (by omega : 7 ≤ 3*m)).mpr l)
  exact fun h => sharp_ne e.1 (h (card_range 3) (card_range 3) e.1.1 e.1.2.1 e.1.2.2.1)

end Ultra
