module

public import Ultra.Local
public import Ultra.Trade
public import Ultra.Examples

@[expose] public section
namespace Ultra
open Finset

variable {m k b : ℕ} {s t : Ids} {X Y : Host}

theorem universal (hb : 1 ≤ b) (hm : 3 ≤ m) : Recovers b m (3*b) := by
  intro s t X Y hs ht hx hy h
  subst b
  exact full hx hy ht.symm hb hm h

theorem two_exact (d : ℕ) : Minimum 2 (27+3*d) 6 := by
  have e := two d
  apply minimum_of_pred (by omega) (by omega) (universal (by decide) (by omega))
  exact fun h => sharp_ne e (h (card_range 2) (card_range 2) e.1 e.2.1 e.2.2.1)

theorem three_exact (hm : 486 ≤ m) :
    (LocalFree 3 m 2 ∧ Minimum 3 m 7) ∨ (¬ LocalFree 3 m 2 ∧ Minimum 3 m 9) := by
  by_cases p : LocalFree 3 m 2
  · refine Or.inl ⟨p,minimum_of_pred (by decide) (by omega)
      ((local_criterion (by decide : 2*3+1 ≤ 7) (by omega : 7 ≤ 3*m)).mpr p) ?_⟩
    obtain ⟨_,_,e,_,_⟩ := all_large m hm
    exact fun h => sharp_ne e (h (card_range 3) (card_range 3) e.1 e.2.1 e.2.2.1)
  · refine Or.inr ⟨p,minimum_of_pred (by decide) (by omega) (universal (by decide) (by omega)) ?_⟩
    exact fun h => p ((local_criterion (by decide : 2*3+1 ≤ 8) (by omega : 8 ≤ 3*m)).mp h)

theorem padding (n d : ℕ) (hn : 1 ≤ n) :
    ¬ Recovers (2^n+d) (n+4) n := by
  let P : Host := fun _ => ⟨1,1,n+2⟩
  let Z := fun b => join (2^n) (family n b) P
  let S := range (2^n+d)
  have hd (b : Bool) : good S (Z b) (n+4) := by
    intro i hi
    unfold Z join; split
    · rename_i h; exact family_good n b _ (mem_range.mpr h)
    · simp [P,Ball.valid,Ball.size]; omega
  have split (b : Bool) (f : FunB) :
      one S (Z b) f = one (range (2^n)) (family n b) f + one (range d) P f := by
    simp only [one,S,Z,sum_range_add]
    congr 1
    · apply sum_congr rfl; intro i hi; simp [join,mem_range.mp hi]
    · apply sum_congr rfl; intro i _; simp [join]
  have deck : Deck S S (Z true) (Z false) n := by
    apply moments_deck (hd true) (hd false)
    intro i j h
    rw [split,split,rows_moments (family_rows n) i j h]
  intro r
  have he := (iso_hist (hd true) (hd false)).mp
    (r (card_range _) (card_range _) (hd true) (hd false) deck)
  apply family_ne n hn
  rw [iso_hist (family_good n true) (family_good n false)]
  intro a
  let f : FunB := fun x => if x = a then 1 else 0
  have c (T : Ids) (W : Host) :
      one T W f = ((T.filter fun i => W i = a).card:ℤ) := sum_boole _ _
  have e : one S (Z true) f = one S (Z false) f := by rw [c,c,he]
  rw [split,split,c,c (range (2^n)) (family n false)] at e
  exact_mod_cast add_right_cancel e

theorem saturation (hn : 5 ≤ m) (hb : 2^(m-4) ≤ b) : Minimum b m (m-3) := by
  have h1 : 1 ≤ b := le_trans (by exact Nat.one_le_pow _ _ (by decide)) hb
  have h2 : m ≤ b*m := by simpa using Nat.mul_le_mul_right m h1
  apply minimum_of_pred (by omega) (by omega)
  · intro s t X Y hs ht hx hy e
    exact cap hx hy (hs.trans ht.symm) (by rw [hs];omega) (by omega) e
  · have h := padding (m-4) (b-2^(m-4)) (by omega)
    rwa [Nat.add_sub_of_le hb, Nat.sub_add_cancel (by omega : 4 ≤ m)] at h

end Ultra
