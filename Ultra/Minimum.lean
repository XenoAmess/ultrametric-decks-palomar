module

public import Ultra.Scale
public import Ultra.Converse

@[expose] public section
namespace Ultra
open Finset Cards

def Distinguishes (b m k : ℕ) :=
  ∀ {s t : Ids} {X Y : Host}, s.card = b → t.card = b → good s X m → good t Y m →
  Subsets s t X Y k → ∀ a : Ball,
    (s.filter fun i => X i = a).card = (t.filter fun i => Y i = a).card

def MinimumSubsets (b m k : ℕ) := 0 < k ∧ k ≤ b*m ∧ Distinguishes b m k ∧
  ∀ j, 0 < j → j < k → ¬ Distinguishes b m j

def Varies (s : Ids) (X : Host) := ∀ z, ¬ constantU s X z

def OnVarying (m k : ℕ) :=
  ∀ {s t : Ids} {X Y : Host}, s.card = 3 → t.card = 3 → good s X m → good t Y m →
  Varies s X → Varies t Y → Subsets s t X Y k → Iso s t X Y

def MinimumVarying (m k : ℕ) :=
  0 < k ∧ k ≤ 3*m ∧ OnVarying m k ∧ ∀ j, 0 < j → j < k → ¬ OnVarying m j

theorem distinguishes_iff (b m k : ℕ) : Distinguishes b m k ↔ Recovers b m k := by
  constructor
  · intro g s t X Y es et hx hy h
    exact (iso_hist hx hy).mpr (g es et hx hy ((subsets_iff (es.trans et.symm)).mpr h))
  · intro g s t X Y es et hx hy h
    exact (iso_hist hx hy).mp (g es et hx hy ((subsets_iff (es.trans et.symm)).mp h))

theorem minimum_iff (b m k : ℕ) : MinimumSubsets b m k ↔ Minimum b m k := by
  simp only [MinimumSubsets,Minimum,distinguishes_iff]

theorem varying_bound {m k : ℕ} (hk : 1 ≤ k) (hn : k ≤ 3*m)
    (h : ∃ X Y, varying m k X Y) (recov : OnVarying m k) : MinimumVarying m k := by
  obtain ⟨X,Y,p,x,y⟩ := h
  refine ⟨hk,hn,recov,?_⟩
  intro j _ lt r
  apply sharp_ne p
  have a := (deck_iff p.1 p.2.1 rfl (by rw [card_range]; omega : k-1 ≤ _)).mp p.2.2.1
  exact r (card_range _) (card_range _) p.1 p.2.1 x y
    ((subsets_iff rfl).mpr (moments_deck p.1 p.2.1 (fun i l w => a i l (by omega))))

theorem varying_upper {m : ℕ} (hm : 3 ≤ m) : OnVarying m 7 := by
  intro s t X Y es et hx hy x _ d
  exact nonconstant hx hy (es.trans et.symm) (by omega : 2*s.card+1 ≤ 7)
    (by rw [es]; omega) (by omega) x ((subsets_iff (es.trans et.symm)).mp d)

theorem no_two_minima {b m k j : ℕ} (f : Minimum b m k) (g : Minimum b m j) : k = j := by
  rcases lt_trichotomy k j with h|h|h
  · exact (g.2.2.2 k f.1 h f.2.2.1).elim
  · exact h
  · exact (f.2.2.2 j g.1 h g.2.2.1).elim

end Ultra
