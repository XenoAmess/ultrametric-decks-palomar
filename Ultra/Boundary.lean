module

public import Ultra.Border

@[expose] public section

namespace Ultra.Border
open Finset
variable {s t : Ids} {X Y : Host}

theorem many_changes (he : s.card = t.card) (e : Moments s t X Y (2*s.card))
    (many : 2 ≤ (changed s t X Y).card) : (changed s t X Y).card = s.card := by
  have ne : ¬ Iso s t X Y := by
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < (changed s t X Y).card)
    exact fun eq => (mem_changed _).mp hz (eq z)
  have sizes := same_size he le_rfl e
  obtain ⟨z,hz,small,big⟩ := obstruction e sizes ne
  have pos : 0 < (fibre s X z).card := by
    by_contra! g
    have h := sizes z
    have a := card_eq_zero.mp (show (fibre s X z).card = 0 by omega)
    have b := card_eq_zero.mp (show (fibre t Y z).card = 0 by omega)
    exact (mem_changed _).mp hz (by simp [mult,hist,a,b,funext_iff])
  have one : (fibre s X z).card = 1 := by
    by_contra! g
    have f : 2 ≤ (fibre s X z).card := by omega
    nlinarith [Nat.mul_le_mul many f]
  rw [one,mul_one] at small
  omega

theorem singletons (sizes : ∀ z, (fibre s X z).card = (fibre t Y z).card)
    (h : (changed s t X Y).card = s.card) {z : ℤ} (hz : z ∈ changed s t X Y) :
    (fibre s X z).card = 1 ∧ (fibre t Y z).card = 1 := by
  let C := changed s t X Y
  have pos (q) (hq : q ∈ C) : 1 ≤ (fibre s X q).card := by
    by_contra! g
    have eq := sizes q
    have a := card_eq_zero.mp (show (fibre s X q).card = 0 by omega)
    have b := card_eq_zero.mp (show (fibre t Y q).card = 0 by omega)
    exact (mem_changed _).mp hq (by simp [mult,hist,a,b,funext_iff])
  have u := pos z hz
  have r : (fibre s X z).card = 1 := by
    by_contra! ne
    have total : ∑ q ∈ C, (fibre s X q).card ≤ s.card := by
      calc
        _ = (s.filter fun i => U (X i) ∈ C).card := by
          simpa [fibre] using sum_fiberwise_eq_sum_filter s C (fun i => U (X i)) (fun _ => (1:ℕ))
        _ ≤ _ := card_filter_le _ _
    have strict : ∑ _q ∈ C, (1:ℕ) < ∑ q ∈ C, (fibre s X q).card :=
      sum_lt_sum pos ⟨z,hz,by omega⟩
    simp only [sum_const,smul_eq_mul,mul_one,C,h] at strict
    exact (not_lt_of_ge total) strict
  exact ⟨r,(sizes z).symm.trans r⟩

def value (s : Ids) (X : Host) (z : ℤ) := localSum s X z 1

theorem single_value {z : ℤ} (a : (fibre s X z).card = 1) (j : ℕ) :
    localSum s X z j = value s X z ^ j := by
  obtain ⟨i,hi⟩ := card_eq_one.mp a
  simp [value,localSum,hi]

theorem changes_ne (sizes : ∀ z, (fibre s X z).card = (fibre t Y z).card)
    (h : (changed s t X Y).card = s.card) {z : ℤ} (hz : z ∈ changed s t X Y) :
    value s X z ≠ value t Y z := by
  obtain ⟨a,b⟩ := singletons sizes h hz
  intro eq
  apply (mem_changed _).mp hz
  funext v
  apply powers_hist (X:=values X) (Y:=values Y) a b
  intro j _
  exact (single_value a j).trans ((congrArg (·^j) eq).trans (single_value b j).symm)

theorem difference (sizes : ∀ z, (fibre s X z).card = (fibre t Y z).card)
    (h : (changed s t X Y).card = s.card) (i j : ℕ) :
    one s X (term i j) - one t Y (term i j) =
      evalSum (changed s t X Y) (fun z => value s X z ^ j - value t Y z ^ j) i := by
  classical
  let D := Nodes s t X Y
  let C := changed s t X Y
  have sub : C ⊆ D := filter_subset _ _
  rw [by_fibres s X (D:=D) (fun r hr => mem_union_left _ (mem_image_of_mem _ hr)),
      by_fibres t Y (D:=D) (fun r hr => mem_union_right _ (mem_image_of_mem _ hr)),
      ← sum_sub_distrib]
  rw [← sum_subset sub (by
    intro z _ hz
    rw [local_eq (not_not.mp (mt (mem_changed z).mpr hz)) j,sub_self])]
  apply sum_congr rfl
  intro z hz
  obtain ⟨a,b⟩ := singletons sizes h hz
  rw [single_value a, single_value b,mul_sub]

def MixedCase (s t : Ids) (X Y : Host) :=
  (∀ z, (fibre s X z).card = (fibre t Y z).card) ∧
  (changed s t X Y).card = s.card ∧
  ∀ i j, 1 ≤ j → j ≤ 3 → 2*i+3*j ≤ 2*s.card →
    one s X (term i j) = one t Y (term i j)

theorem boundary {m : ℕ} (hx : good s X m) (hy : good t Y m) (he : s.card = t.card)
    (hm : 3 ≤ m) : Cards.Subsets s t X Y (2*s.card) ↔
    (∀ z j, 3*j ≤ 2*s.card → localSum s X z j = localSum t Y z j) ∨ MixedCase s t X Y := by
  rw [Cards.subset_moments hx hy he (by rw [mul_comm];exact Nat.mul_le_mul_left _ (by omega : 2 ≤ m))]
  constructor
  · intro e
    by_cases many : 2 ≤ (changed s t X Y).card
    · exact .inr ⟨same_size he le_rfl e,many_changes he e many,fun i j _ _ h => e i j h⟩
    left
    intro z j hj
    by_cases h : mult s X z = mult t Y z
    · exact local_eq h j
    exact isolate e j (by intro i hi; omega) z ((mem_changed z).mpr h)
  · rintro (a|⟨sizes,card,low⟩)
    · exact local_moments a
    have short (j : ℕ) (p : 1 ≤ j) (q : j ≤ 3) :
        layer (changed s t X Y) (value s X) (value t Y) j := by
      intro i hi
      rw [card] at hi
      rw [← difference sizes card,low i j p q hi,sub_self]
    have full := three_layers (fun _ hz => changes_ne sizes card hz)
      (short 1 (by decide) (by decide)) (short 2 (by decide) (by decide)) (short 3 (by decide) (by decide))
    intro i j hi
    exact sub_eq_zero.mp ((difference sizes card i j).trans (full j i (by rwa [card])))

end Ultra.Border
