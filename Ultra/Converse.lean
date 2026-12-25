module

public import Ultra.Mixed
public import Ultra.Subset

@[expose] public section

namespace Ultra.Sieve
open Finset

variable {m : ℕ}

theorem realize {u v w a b c d e f : ℤ} (hm : 3 ≤ m)
    (ha : Entry m u a) (hb : Entry m u b) (hc : Entry m v c) (hd : Entry m v d)
    (he : Entry m w e) (hf : Entry m w f) (ab : b < a) (cd : d < c)
    (p : a-b + (c-d) = e-f) (q : u*(a-b) + v*(c-d) = w*(e-f))
    (r : a^2-b^2 + (c^2-d^2) = e^2-f^2) (ne : u ≠ v) :
    ∃ X Y, witness m X Y := by
  have wu : w ≠ u := by
    intro h; subst w
    have eq : (v-u)*(c-d) = 0 := by linear_combination q - u*p
    exact mul_ne_zero (sub_ne_zero.mpr ne.symm) (by omega) eq
  have wv : w ≠ v := by
    intro h; subst w
    have eq : (u-v)*(a-b) = 0 := by linear_combination q - v*p
    exact mul_ne_zero (sub_ne_zero.mpr ne) (by omega) eq
  obtain ⟨A,ga,ua,va⟩ := ha
  obtain ⟨B,gb,ub,vb⟩ := hb
  obtain ⟨C,gc,uc,vc⟩ := hc
  obtain ⟨D,gd,ud,vd⟩ := hd
  obtain ⟨E,ge,ue,ve⟩ := he
  obtain ⟨F,gf,uf,vf⟩ := hf
  refine ⟨row3 A C F 0,row3 B D E 0,test_three hm ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro i hi; simp at hi; interval_cases i <;> simp [row3] <;> assumption
  · intro i hi; simp at hi; interval_cases i <;> simp [row3] <;> assumption
  · simpa [row3,ua,uc] using ne
  · simpa [row3,ub,ud] using ne
  · intro i j h
    have hi : i ≤ 3 := by omega
    have hj : j ≤ 2 := by omega
    interval_cases j <;> interval_cases i <;> try omega
    all_goals simp [one,sum_range_succ,term,row3,ua,ub,uc,ud,ue,uf,va,vb,vc,vd,ve,vf]
    all_goals first | linear_combination p | linear_combination q | linear_combination r
  · simp [one,sum_range_succ,term,row3,ua,ub,uc,ud,ue,uf,va,vb,vc,vd,ve,vf]
    intro eq
    have z : (u-v)*(u-w)*(a-b) = 0 := by
      linear_combination eq - (v+w)*q + v*w*p
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr wu.symm))
      (by omega) z

theorem mixed_iff (hm : 3 ≤ m) :
    (∃ X Y, sharp 3 m 7 X Y) ↔ ¬ NoMix m := by
  constructor
  · rintro ⟨X,Y,g,k,e,h⟩ n
    have f := (deck_iff g k rfl (by rw [card_range]; omega : 6 ≤ _)).mp e
    exact h (moments_deck g k (raise_seven n (card_range _) (card_range _) g k f))
  · intro h
    by_contra no
    apply h
    intro u v w a b c d e f ha hb hc hd he hf ab cd _ p q r
    by_contra ne
    obtain ⟨X,Y,H,_,_⟩ := realize hm ha hb hc hd he hf ab cd p q r ne
    exact no ⟨X,Y,H⟩

theorem persistent {d : ℕ} (hm : 3 ≤ m) (h : ∃ X Y, sharp 3 m 7 X Y) :
    ∃ X Y, sharp 3 (m+3*d) 7 X Y :=
  (mixed_iff (by omega)).mpr (fun p => (mixed_iff hm).mp h (down d p))

end Ultra.Sieve
