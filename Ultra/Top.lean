module

public import Ultra.High

@[expose] public section

namespace Ultra
open Finset

def constantU (s : Ids) (X : Host) (z : ℤ) := ∀ i ∈ s, U (X i) = z
def Critical (s t : Ids) (X Y : Host) :=
  ∃ z, constantU s X z ∧ constantU t Y z ∧
    hist s (values X) ≠ hist t (values Y) ∧
    ∀ j < s.card, ∑ i ∈ s, values X i ^ j = ∑ i ∈ t, values Y i ^ j

variable {m k : ℕ} {s t : Ids} {X Y : Host}

theorem large_fibre (hx : good s X m) (hy : good t Y m) (he : s.card = t.card)
    (hk : 2*s.card+1 ≤ k) (hn : k ≤ s.card*m)
    (e : Deck s t X Y k) {z} (hz : mult s X z ≠ mult t Y z) :
    k < 3*(fibre s X z).card := by
  have h := (high_iff hx hy he hk hn).mp e z
  have r := h 0 (by omega)
  simp [localSum] at r
  by_contra! a
  apply hz
  apply funext
  apply powers_hist (X:=values X) (Y:=values Y) rfl r.symm
  intro j hj; exact h j (by omega)

theorem critical_iff (hx : good s X m) (hy : good t Y m) (he : s.card = t.card)
    (hb : 2 ≤ s.card) (hm : 3 ≤ m) (hk : 2*s.card+1 ≤ k)
    (hl : 3*(s.card-1) ≤ k) (hu : k < 3*s.card) :
    Deck s t X Y k ∧ ¬ Iso s t X Y ↔ Critical s t X Y := by
  have hn : k ≤ s.card*m := le_trans hu.le (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hm)
  constructor
  · rintro ⟨e,ne⟩
    unfold Iso at ne
    push Not at ne
    obtain ⟨z,hz⟩ := ne
    have h := (high_iff hx hy he hk hn).mp e z
    have hs := h 0 (by omega)
    simp [localSum] at hs
    have p := large_fibre hx hy he hk hn e hz
    have a : fibre s X z = s := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have b : fibre t Y z = t := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    refine ⟨z, filter_eq_self.mp a,filter_eq_self.mp b,?_,?_⟩
    · simpa [mult,a,b] using hz
    · intro j hj
      simpa [localSum,a,b] using h j (by omega)
  · rintro ⟨z,h1,h2,h3,h4⟩
    have a : fibre s X z = s := filter_eq_self.mpr h1
    have b : fibre t Y z = t := filter_eq_self.mpr h2
    constructor
    · apply moments_deck hx hy
      intro i j w
      rw [by_fibres s X (D:={z}) (fun r hr => by simp [h1 r hr]),
          by_fibres t Y (D:={z}) (fun r hr => by simp [h2 r hr])]
      simp only [sum_singleton,localSum,a,b,h4 j (by omega)]
    · intro f
      exact h3 (by simpa [mult,a,b] using f z)

theorem nonconstant (hx : good s X m) (hy : good t Y m) (he : s.card = t.card)
    (hk : 2*s.card+1 ≤ k) (hn : k ≤ s.card*m)
    (hl : 3*(s.card-1) ≤ k) (nc : ∀ z, ¬ constantU s X z)
    (e : Deck s t X Y k) : Iso s t X Y := by
  intro z
  by_contra hz
  have p := large_fibre hx hy he hk hn e hz
  have a : fibre s X z = s := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  exact nc z (filter_eq_self.mp a)

theorem plateau (hx : good s X m) (hy : good t Y m) (he : s.card = t.card)
    (hk : 2*s.card+1 ≤ k) (hn : k ≤ s.card*m)
    (e : Deck s t X Y k) : Deck s t X Y (k / 3 * 3 + 2) := by
  apply moments_deck hx hy
  apply local_moments
  intro z j hj
  exact (high_iff hx hy he hk hn).mp e z j (by omega)

end Ultra
