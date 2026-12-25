module

public import Ultra.Numbers

@[expose] public section

namespace Ultra
open Finset Sieve

theorem noCommon {s t : Ids} {X Y : Host} (e : s.card = t.card) (h : Critical s t X Y)
    {i j : ℕ} (hi : i ∈ s) (hj : j ∈ t) : V (X i) ≠ V (Y j) := by
  obtain ⟨_,_,_,ne,p⟩ := h
  intro f
  change values X i = values Y j at f
  have g : Powers (s.erase i) (t.erase j) (values X) (values Y) (s.card-1) := by
    intro l hl
    have := card_pos.mpr ⟨i,hi⟩
    rw [sum_erase_eq_sub hi,sum_erase_eq_sub hj,f,p l (by omega)]
  have r := powers_hist (card_erase_of_mem hi) ((card_erase_of_mem hj).trans (by rw [e])) g
  apply ne; funext x
  have step (S : Ids) (F : ℕ → ℤ) (a : ℕ) (ha : a ∈ S) :
      hist S F x = hist (S.erase a) F x + if F a = x then 1 else 0 := by
    unfold hist
    conv => lhs; rw [← insert_erase ha, filter_insert]
    split <;> simp
  rw [step s _ i hi,step t _ j hj,f,r]

theorem keyUnique {a b c d q u : ℤ} (x : b < a) (p : a-b = c-d)
    (h : q*(a-b) = u*(c-d)) (e : a^2-b^2 = c^2-d^2) : q = u ∧ a = c ∧ b = d := by
  have nz : a-b ≠ 0 := by omega
  rw [← p] at h
  have y : a+b = c+d := by
    apply mul_left_cancel₀ nz
    linear_combination e - (c+d)*p
  exact ⟨mul_right_cancel₀ nz h,by omega,by omega⟩

theorem chain {m : ℕ} {u a b c d e f : ℤ} (l : LocalFree 3 m 2)
    (ha : Entry m u a) (hb : Entry m u b) (hc : Entry m u c) (hd : Entry m u d)
    (he : Entry m u e) (hf : Entry m u f) (ab : b < a) (cd : d < c)
    (p : a-b+(c-d) = e-f) (r : a^2-b^2+(c^2-d^2) = e^2-f^2) :
    (a=e ∧ b=c ∧ d=f) ∨ (c=e ∧ d=a ∧ b=f) := by
  obtain ⟨A,ga,ua,va⟩ := ha
  obtain ⟨B,gb,ub,vb⟩ := hb
  obtain ⟨C,gc,uc,vc⟩ := hc
  obtain ⟨D,gd,ud,vd⟩ := hd
  obtain ⟨E,ge,ue,ve⟩ := he
  obtain ⟨F,gf,uf,vf⟩ := hf
  let X := row3 A C F 0
  let Y := row3 B D E 0
  have h : hist (range 3) (values X) = hist (range 3) (values Y) := by
    apply l (z:=u) (card_range 3) (card_range 3)
    · intro i hi; simp at hi; interval_cases i <;> simp [X,row3] <;> assumption
    · intro i hi; simp at hi; interval_cases i <;> simp [Y,row3] <;> assumption
    · intro i hi; simp at hi; interval_cases i <;> simp [X,row3,ua,uc,uf]
    · intro i hi; simp at hi; interval_cases i <;> simp [Y,row3,ub,ud,ue]
    · intro j hj; interval_cases j
      all_goals simp [values,X,Y,row3,sum_range_succ,va,vb,vc,vd,ve,vf]
      all_goals first | linear_combination p | linear_combination r
  have support (x : ℤ) : (x=a ∨ x=c ∨ x=f) ↔ (x=b ∨ x=d ∨ x=e) := by
    have aux (W : Host) : 0 < hist (range 3) (values W) x ↔
        x = V (W 0) ∨ x = V (W 1) ∨ x = V (W 2) := by
      unfold hist; rw [Finset.card_pos]
      constructor
      · rintro ⟨i,hi⟩
        obtain ⟨hi,g⟩ := Finset.mem_filter.mp hi
        rw [Finset.mem_range] at hi
        change V (W i) = x at g
        interval_cases i <;> simp [g]
      · rintro (rfl|rfl|rfl)
        · exact ⟨0,Finset.mem_filter.mpr ⟨by decide,rfl⟩⟩
        · exact ⟨1,Finset.mem_filter.mpr ⟨by decide,rfl⟩⟩
        · exact ⟨2,Finset.mem_filter.mpr ⟨by decide,rfl⟩⟩
    have z := aux X
    rw [h,aux Y] at z
    simpa [X,Y,row3,va,vb,vc,vd,ve,vf] using z.symm
  have g := (support a).mp (by simp); have k := (support b).mpr (by simp)
  have j := (support c).mp (by simp)
  omega

end Ultra
