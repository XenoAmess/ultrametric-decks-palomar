module

public import Ultra.Six

@[expose] public section
namespace Ultra
open Finset

def occ (s : Ids) (X : Host) (a : Ball) : ℤ :=
  (s.filter fun i => X i = a).card

def Small (m k : ℕ) (a b c d e : Ball) :=
  (∀ x : Ball, x.valid m → x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e) ∧
  (∀ x : Ball, x.valid m → ∀ f : FunB,
    f x = (if x=a then f a else 0) + (if x=b then f b else 0) +
    (if x=c then f c else 0) + (if x=d then f d else 0) + (if x=e then f e else 0)) ∧
  ∀ A B C D E : ℤ,
    -3 ≤ A → A ≤ 3 → -3 ≤ B → B ≤ 3 → -3 ≤ C → C ≤ 3 →
    -3 ≤ D → D ≤ 3 → -3 ≤ E → E ≤ 3 →
    (∀ i j, 2*i+3*j ≤ k →
      A * term i j a + B * term i j b + C * term i j c + D * term i j d + E * term i j e = 0) →
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0

theorem tiny_rec {m k : ℕ} {a b c d e : Ball} (sm : Small m k a b c d e)
    (hn : k ≤ 3*m) : Recovers 3 m k := by
  intro s t X Y es et hx hy h
  have sumOcc {r : Ids} {Z : Host} (g : good r Z m) (f : FunB) :
      one r Z f = occ r Z a * f a + occ r Z b * f b + occ r Z c * f c +
        occ r Z d * f d + occ r Z e * f e := by
    unfold one
    rw [sum_congr rfl (fun i hi => sm.2.1 _ (g i hi) f)]
    simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,occ]
  let z := fun p => occ s X p - occ t Y p
  have bd (p : Ball) : -3 ≤ z p ∧ z p ≤ 3 := by
    have h1 := card_filter_le s (fun i => X i = p)
    have h2 := card_filter_le t (fun i => Y i = p)
    unfold z occ; omega
  have g := sm.2.2 (z a) (z b) (z c) (z d) (z e) (bd _).1 (bd _).2
    (bd _).1 (bd _).2 (bd _).1 (bd _).2 (bd _).1 (bd _).2 (bd _).1 (bd _).2 (by
      intro i j w
      have h' := (deck_iff hx hy (es.trans et.symm) (by rwa [es])).mp h i j w
      rw [sumOcc hx,sumOcc hy] at h'
      dsimp [z]; linear_combination h')
  rw [iso_hist hx hy]
  intro x
  by_cases v : x.valid m
  · have zg : z x = 0 := by
      rcases sm.1 x v with rfl|rfl|rfl|rfl|rfl <;> tauto
    unfold z occ at zg; omega
  · have empty {r : Ids} {Z : Host} (goodZ : good r Z m) :
        (r.filter fun i => Z i = x) = ∅ := by
      ext i; simp; intro hi eq; exact v (eq ▸ goodZ i hi)
    rw [empty hx,empty hy]

theorem size_seven : Recovers 3 7 3 := by
  let a : Ball := ⟨1,1,5⟩
  let b : Ball := ⟨1,2,4⟩
  let c : Ball := ⟨1,3,3⟩
  let d : Ball := ⟨2,2,3⟩
  let e : Ball := ⟨1,1,1000⟩
  have cover : ∀ x : Ball, x.valid 7 → x = a ∨ x = b ∨ x = c ∨ x = d := by
    rintro ⟨x,y,z⟩ h
    simp [a,b,c,d,Ball.valid,Ball.size] at *; omega
  intro s t X Y es et hx hy dd
  refine tiny_rec (m:=7) (k:=3) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) ?_ (by decide) es et hx hy dd
  refine ⟨fun x h => ?_,fun x h f => ?_,?_⟩
  · have := cover x h; tauto
  · rcases cover x h with rfl|rfl|rfl|rfl <;> simp [a,b,c,d,e]
  · intro A B C D E a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 r
    have h := r 0 0 (by decide)
    have i := r 1 0 (by decide)
    have j := r 0 1 (by decide)
    norm_num [a,b,c,d,e,term,U,V,Ball.u,Ball.v] at h i j
    have en : E = 0 := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt|gt <;> linarith
    subst E
    omega

theorem size_eight : Recovers 3 8 4 := by
  let a : Ball := ⟨1,1,6⟩
  let b : Ball := ⟨1,2,5⟩
  let c : Ball := ⟨1,3,4⟩
  let d : Ball := ⟨2,2,4⟩
  let e : Ball := ⟨2,3,3⟩
  have cover : ∀ x : Ball, x.valid 8 → x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := by
    rintro ⟨x,y,z⟩ h
    simp [a,b,c,d,e,Ball.valid,Ball.size] at *; omega
  intro s t X Y es et hx hy dd
  refine tiny_rec (m:=8) (k:=4) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) ?_ (by decide) es et hx hy dd
  refine ⟨cover,fun x h f => ?_,?_⟩
  · rcases cover x h with rfl|rfl|rfl|rfl|rfl <;> simp [a,b,c,d,e]
  · intro A B C D E a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 r
    have h := r 0 0 (by decide)
    have i := r 1 0 (by decide)
    have j := r 0 1 (by decide)
    have l := r 2 0 (by decide)
    norm_num [a,b,c,d,e,term,U,V,Ball.u,Ball.v] at h i j l
    omega


theorem fail_small {m k : ℕ} {X Y : Host} (hx : good (range 3) X m)
    (hy : good (range 3) Y m) (eq : Moments (range 3) (range 3) X Y k)
    (i j : ℕ) (ne : one (range 3) X (term i j) ≠ one (range 3) Y (term i j)) :
    ¬ Recovers 3 m k := by
  intro h
  have e := h (card_range _) (card_range _) hx hy (moments_deck hx hy eq)
  exact ne (local_moments (k:=2*i+3*j) (fun z l _ => local_eq (e z) l) i j le_rfl)

theorem from_cap {m k : ℕ} (hm : m ≤ k+3) (hn : k ≤ 3*m) :
    Recovers 3 m k := by
  intro s t X Y es et hx hy h
  exact cap hx hy (es.trans et.symm) (by rwa [es]) hm h

theorem tiny_one {m : ℕ} (hm : 3 ≤ m) (hu : m ≤ 4) : Minimum 3 m 1 :=
  ⟨by decide, by omega, from_cap (m:=m) (k:=1) hu (by omega), fun j h1 h2 => by omega⟩

theorem tiny5 : Minimum 3 5 2 := by
  apply minimum_of_pred (by decide) (by decide) (from_cap (by decide) (by decide))
  let X := row3 ⟨1,1,3⟩ ⟨1,1,3⟩ ⟨1,2,2⟩ 0
  let Y := row3 ⟨1,1,3⟩ ⟨1,1,3⟩ ⟨1,1,3⟩ 0
  refine fail_small (X:=X) (Y:=Y) ?_ ?_ ?_ 1 0 (by norm_num [X,Y,one,sum_range_succ,term,U,V,Ball.u,Ball.v,row3])
  · intro r hr; simp at hr; interval_cases r <;> norm_num [X,Y,row3,Ball.valid,Ball.size]
  · intro r hr; simp at hr; interval_cases r <;> norm_num [X,Y,row3,Ball.valid,Ball.size]
  · intro i j h
    have hi : i ≤ 0 := by omega
    have hj : j ≤ 0 := by omega
    interval_cases j; interval_cases i; first | omega | norm_num [X,Y,one,sum_range_succ,term,U,V,Ball.u,Ball.v,row3]


theorem tiny6 : Minimum 3 6 3 := by
  apply minimum_of_pred (by decide) (by decide) (from_cap (by decide) (by decide))
  let X := row3 ⟨1,2,3⟩ ⟨1,2,3⟩ ⟨1,2,3⟩ 0
  let Y := row3 ⟨1,1,4⟩ ⟨2,2,2⟩ ⟨2,2,2⟩ 0
  refine fail_small (X:=X) (Y:=Y) ?_ ?_ ?_ 0 1 (by norm_num [X,Y,one,sum_range_succ,term,U,V,Ball.u,Ball.v,row3])
  · intro r hr; simp at hr; interval_cases r <;> norm_num [X,Y,row3,Ball.valid,Ball.size]
  · intro r hr; simp at hr; interval_cases r <;> norm_num [X,Y,row3,Ball.valid,Ball.size]
  · intro i j h
    have hi : i ≤ 1 := by omega
    have hj : j ≤ 0 := by omega
    interval_cases j; interval_cases i <;> first | omega | norm_num [X,Y,one,sum_range_succ,term,U,V,Ball.u,Ball.v,row3]


theorem tiny7 : Minimum 3 7 3 := by
  apply minimum_of_pred (by decide) (by decide) size_seven
  let X := row3 ⟨1,1,5⟩ ⟨1,3,3⟩ ⟨1,3,3⟩ 0
  let Y := row3 ⟨1,1,5⟩ ⟨1,2,4⟩ ⟨2,2,3⟩ 0
  refine fail_small (X:=X) (Y:=Y) ?_ ?_ ?_ 0 1 (by norm_num [X,Y,one,sum_range_succ,term,U,V,Ball.u,Ball.v,row3])
  · intro r hr; simp at hr; interval_cases r <;> norm_num [X,Y,row3,Ball.valid,Ball.size]
  · intro r hr; simp at hr; interval_cases r <;> norm_num [X,Y,row3,Ball.valid,Ball.size]
  · intro i j h
    have hi : i ≤ 1 := by omega
    have hj : j ≤ 0 := by omega
    interval_cases j; interval_cases i <;> first | omega | norm_num [X,Y,one,sum_range_succ,term,U,V,Ball.u,Ball.v,row3]


theorem tiny8 : Minimum 3 8 4 := by
  apply minimum_of_pred (by decide) (by decide) size_eight
  let X := row3 ⟨1,2,5⟩ ⟨1,2,5⟩ ⟨1,2,5⟩ 0
  let Y := row3 ⟨1,1,6⟩ ⟨1,3,4⟩ ⟨1,3,4⟩ 0
  refine fail_small (X:=X) (Y:=Y) ?_ ?_ ?_ 2 0 (by norm_num [X,Y,one,sum_range_succ,term,U,V,Ball.u,Ball.v,row3])
  · intro r hr; simp at hr; interval_cases r <;> norm_num [X,Y,row3,Ball.valid,Ball.size]
  · intro r hr; simp at hr; interval_cases r <;> norm_num [X,Y,row3,Ball.valid,Ball.size]
  · intro i j h
    have hi : i ≤ 1 := by omega
    have hj : j ≤ 1 := by omega
    interval_cases j <;> interval_cases i <;> first | omega | norm_num [X,Y,one,sum_range_succ,term,U,V,Ball.u,Ball.v,row3]

end Ultra
