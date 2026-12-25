module

public import Ultra.Bridge
public import Ultra.Move

@[expose] public section
namespace Ultra.Sieve
open Finset

theorem shift_entry {m : ℕ} {u a : ℤ} (d : ℕ) (e : Entry m u a) :
    Entry (m+3*d) (u+2*d*(m:ℤ)+3*(d:ℤ)^2)
      (a+d*u+(d:ℤ)^2*m+(d:ℤ)^3) := by
  obtain ⟨x,hx,rfl,rfl⟩ := e
  refine ⟨plus d x,?_,?_,?_⟩
  · simp [plus,Ball.valid,Ball.size] at hx ⊢; omega
  · rw [valid_size hx]; simp [U,plus,Ball.u]; ring
  · rw [valid_size hx]; simp [U,V,plus,Ball.u,Ball.v]; ring

theorem down {m : ℕ} (d : ℕ) (n : NoMix (m+3*d)) : NoMix m := by
  intro u v w a b c t e f ha hb hc ht he hf h1 h2 h3 p q r
  have g := n (shift_entry d ha) (shift_entry d hb) (shift_entry d hc)
    (shift_entry d ht) (shift_entry d he) (shift_entry d hf)
    (by omega) (by omega) (by omega) (by omega)
    (by linear_combination q + (2*(d:ℤ)*m + 3*(d:ℤ)^2)*p)
    (by linear_combination r + 2*(d:ℤ)*q + (2*((d:ℤ)^2*m + (d:ℤ)^3))*p)
  omega

theorem mixed_cancel {m : ℕ} (n : NoMix m) {u v w a b c d e f : ℤ}
    (ha : Entry m u a) (hb : Entry m u b) (hc : Entry m v c) (hd : Entry m v d)
    (he : Entry m w e) (hf : Entry m w f)
    (p : a-b + (c-d) + (e-f) = 0) (q : u*(a-b) + v*(c-d) + w*(e-f) = 0)
    (r : a^2-b^2 + (c^2-d^2) + (e^2-f^2) = 0) :
    u^2*(a-b) + v^2*(c-d) + w^2*(e-f) = 0 := by
  by_contra bad
  have g : (u-v)*(u-w)*(a-b) ≠ 0 := by
    intro z; apply bad; linear_combination z + (v+w)*q - v*w*p
  have h : (v-u)*(v-w)*(c-d) ≠ 0 := by
    intro z; apply bad; linear_combination z + (u+w)*q - u*w*p
  have j : (w-u)*(w-v)*(e-f) ≠ 0 := by
    intro z; apply bad; linear_combination z + (u+v)*q - u*v*p
  simp only [ne_eq,mul_eq_zero,sub_eq_zero,not_or] at g h j
  rcases lt_or_gt_of_ne g.2 with x|x <;> rcases lt_or_gt_of_ne h.2 with y|y
  · exact g.1.1 (n hb ha hd hc he hf x y (by omega) (by omega)
      (by linear_combination -q) (by linear_combination -r))
  · rcases lt_or_gt_of_ne j.2 with z|z
    · exact g.1.2 (n hb ha hf he hc hd x z (by omega) (by omega)
        (by linear_combination -q) (by linear_combination -r))
    · exact h.1.2 (n hc hd he hf hb ha y z (by omega) (by omega)
        (by linear_combination q) (by linear_combination r))
  · rcases lt_or_gt_of_ne j.2 with z|z
    · exact h.1.2 (n hd hc hf he ha hb y z (by omega) (by omega)
        (by linear_combination -q) (by linear_combination -r))
    · exact g.1.2 (n ha hb he hf hd hc x z (by omega) (by omega)
        (by linear_combination q) (by linear_combination r))
  · exact g.1.1 (n ha hb hc hd hf he x y (by omega) (by omega)
      (by linear_combination q) (by linear_combination r))

variable {m : ℕ} {s t : Ids} {X Y : Host}

theorem pair_rows (es : s.card = 3) (et : t.card = 3) (h : Moments s t X Y 6) :
    ∃ a b c d e f, s = {a,b,c} ∧ t = {d,e,f} ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f ∧
    U (X a) = U (Y d) ∧ U (X b) = U (Y e) ∧ U (X c) = U (Y f) := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp es
  have matchOne (r t : Ids) (i : ℕ) (hi : i ∈ r)
      (he : ∀ z, (fibre r X z).card = (fibre t Y z).card) :
      ∃ j ∈ t, U (X i) = U (Y j) ∧ ∀ z,
        (fibre (r.erase i) X z).card = (fibre (t.erase j) Y z).card := by
    have pos : 0 < (fibre t Y (U (X i))).card := by
      rw [← he]; exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
    obtain ⟨j,hj⟩ := card_pos.mp pos
    obtain ⟨hj,e⟩ := mem_filter.mp hj
    refine ⟨j,hj,e.symm,fun z => ?_⟩
    have f := he z
    unfold fibre at *
    rw [filter_erase,filter_erase]
    by_cases g : U (X i) = z
    · rw [card_erase_of_mem (mem_filter.mpr ⟨hi,g⟩),
          card_erase_of_mem (mem_filter.mpr ⟨hj,e.trans g⟩),f]
    · simp [g,e,f]
  obtain ⟨d,hd,ad,p⟩ := matchOne _ t a (by simp) (same_size (es.trans et.symm) (by omega) h)
  simp [ab,ac] at p
  obtain ⟨e,he,be,q⟩ := matchOne _ _ b (by simp) p
  simp [bc] at q
  obtain ⟨f,hf,cf,_⟩ := matchOne _ _ c (by simp) q
  simp only [mem_erase] at he hf
  refine ⟨a,b,c,d,e,f,rfl,?_,ab,ac,bc,he.1.symm,hf.2.1.symm,hf.1.symm,ad,be,cf⟩
  have hh := he.2
  have hh2 := hf.2.2
  exact (eq_of_subset_of_card_le (by intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;> assumption : ({d,e,f} : Ids) ⊆ t)
    (by simp [et,he.1.symm,hf.1.symm,hf.2.1.symm])).symm

theorem raise_seven (n : NoMix m) (es : s.card = 3) (et : t.card = 3)
    (hx : good s X m) (hy : good t Y m) (h : Moments s t X Y 6) : Moments s t X Y 7 := by
  intro i j hij
  by_cases low : 2*i+3*j ≤ 6
  · exact h i j low
  obtain ⟨rfl,rfl⟩ : i = 2 ∧ j = 1 := by omega
  obtain ⟨a,b,c,d,e,f,rfl,rfl,ab,ac,bc,de,df,ef,ad,be,cf⟩ := pair_rows es et h
  have p := h 0 1 (by decide)
  have q := h 1 1 (by decide)
  have r := h 0 2 (by decide)
  simp [one,term,ab,ac,bc,de,df,ef,← ad,← be,← cf] at p q r ⊢
  have z := mixed_cancel n
    (a:=V (X a)) (u:=U (X a)) ⟨X a,hx a (by simp),rfl,rfl⟩
    (b:=V (Y d)) ⟨Y d,hy d (by simp),ad.symm,rfl⟩
    (c:=V (X b)) (v:=U (X b)) ⟨X b,hx b (by simp),rfl,rfl⟩
    (d:=V (Y e)) ⟨Y e,hy e (by simp),be.symm,rfl⟩
    (e:=V (X c)) (w:=U (X c)) ⟨X c,hx c (by simp),rfl,rfl⟩
    (f:=V (Y f)) ⟨Y f,hy f (by simp),cf.symm,rfl⟩
    (by linear_combination p) (by linear_combination q) (by linear_combination r)
  linear_combination z

theorem six_suffices (hm : 3 ≤ m) (n : NoMix m) (l : LocalFree 3 m 2) :
    Recovers 3 m 6 := by
  intro s t X Y es et hx hy e
  have h := (deck_iff hx hy (es.trans et.symm) (by rw [es];omega)).mp e
  exact (local_criterion (by decide : 2*3+1 ≤ 7) (by omega : 7 ≤ 3*m)).mpr l
    es et hx hy (moments_deck hx hy (raise_seven n es et hx hy h))

end Ultra.Sieve
