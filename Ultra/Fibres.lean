module

public import Ultra.Deck

@[expose] public section
namespace Ultra
open Finset

def fibre (s : Ids) (X : Host) (z : ℤ) := s.filter fun i => U (X i) = z
def values (X : Host) := fun i => V (X i)
def mult (s : Ids) (X : Host) (z : ℤ) := hist (fibre s X z) (values X)
def localSum (s : Ids) (X : Host) (z : ℤ) (j : ℕ) :=
  ∑ i ∈ fibre s X z, (values X i)^j
def Iso (s t : Ids) (X Y : Host) := ∀ z, mult s X z = mult t Y z

variable {m k : ℕ} {s t : Ids} {X Y : Host}

theorem ball_unique {a b : Ball} (ha : a.valid m) (hb : b.valid m)
    (u : U a = U b) (v : V a = V b) : a = b := by
  have prod (x : ℤ) :
      (x-a.x)*(x-a.y)*(x-a.z) = (x-b.x)*(x-b.y)*(x-b.z) := by
    have h := (valid_size ha).symm.trans (valid_size hb)
    simp [U,V,Ball.u,Ball.v] at u v
    linear_combination -x^2 * h + x * u - v
  have sz := ha.2.2.2.trans hb.2.2.2.symm
  obtain ⟨_,ha1,ha2,_⟩ := ha
  obtain ⟨_,hb1,hb2,_⟩ := hb
  have ends (w : ℕ) : w = a.x ∨ w = a.y ∨ w = a.z ↔
      w = b.x ∨ w = b.y ∨ w = b.z := by
    have h := congrArg (· = 0) (prod w)
    simpa [mul_eq_zero,sub_eq_zero,or_assoc] using (iff_of_eq h)
  have p := (ends a.x).mp (by simp)
  have q := (ends b.x).mpr (by simp)
  have r := (ends a.z).mp (by simp)
  have l := (ends b.z).mpr (by simp)
  unfold Ball.size at sz
  have e1 : a.x = b.x := by omega
  have e2 : a.y = b.y := by omega
  have e3 : a.z = b.z := by omega
  cases a; cases b; congr

theorem iso_hist (hx : good s X m) (hy : good t Y m) :
    Iso s t X Y ↔ ∀ a : Ball,
    (s.filter fun i => X i = a).card = (t.filter fun i => Y i = a).card := by
  have eq (r : Ids) (Z : Host) (h : good r Z m) (a : Ball) (ha : a.valid m) :
      mult r Z (U a) (V a) = (r.filter fun i => Z i = a).card := by
    unfold mult hist fibre values
    rw [filter_filter]
    congr 1
    apply filter_congr
    intro i hi
    exact ⟨fun e => ball_unique (h i hi) ha e.1 e.2,fun e => by simp [e]⟩
  constructor
  · intro h a
    by_cases ha : a.valid m
    · rw [← eq s X hx a ha, ← eq t Y hy a ha, h]
    · have empty (r : Ids) (Z : Host) (hz : good r Z m) :
          (r.filter fun i => Z i = a) = ∅ := by
        ext i; simp; intro hi he; exact ha (he ▸ hz i hi)
      rw [empty s X hx, empty t Y hy]
  · intro h z
    funext w
    by_cases ex : ∃ a : Ball, a.valid m ∧ U a = z ∧ V a = w
    · obtain ⟨a,ha,rfl,rfl⟩ := ex
      rw [eq s X hx a ha, eq t Y hy a ha, h]
    · have zero (r : Ids) (Z : Host) (hz : good r Z m) : mult r Z z w = 0 := by
        apply card_eq_zero.mpr
        ext i
        simp [fibre,values]
        intro hmem; obtain ⟨hs,hv⟩ := mem_filter.mp hmem; obtain ⟨hi,hu⟩ := mem_filter.mp hs
        exact ex ⟨_,hz i hi,hu,hv⟩
      rw [zero s X hx, zero t Y hy]

theorem sum_by_value (r : Ids) (F : ℕ → ℤ) (D : Finset ℤ) (h : ∀ i ∈ r, F i ∈ D)
    (j : ℕ) : ∑ i ∈ r, F i ^ j = ∑ z ∈ D, (hist r F z : ℤ) * z^j := by
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro z _
  rw [sum_congr rfl (g := fun _ => z^j) (fun i hi => by rw [(mem_filter.mp hi).2])]
  simp [hist]

theorem local_eq {z : ℤ} (e : mult s X z = mult t Y z) (j : ℕ) :
    localSum s X z j = localSum t Y z j := by
  let D := (fibre s X z).image (values X) ∪ (fibre t Y z).image (values Y)
  unfold localSum
  rw [sum_by_value _ _ D (fun i hi => mem_union_left _ (mem_image_of_mem _ hi)),
      sum_by_value (fibre t Y z) _ D (fun i hi => mem_union_right _ (mem_image_of_mem _ hi))]
  unfold mult at e
  rw [e]

theorem same_size (he : s.card = t.card) (hk : 2*s.card ≤ k) (h : Moments s t X Y k) :
    ∀ z, (fibre s X z).card = (fibre t Y z).card := by
  apply powers_hist (X := fun i => U (X i)) (Y := fun i => U (Y i)) rfl he.symm
  intro j hj
  simpa [one,term] using h j 0 (by omega)

theorem by_fibres (s : Ids) (X : Host) {D : Finset ℤ} (hd : ∀ i ∈ s, U (X i) ∈ D)
    (i j : ℕ) : one s X (term i j) = ∑ z ∈ D, z^i * localSum s X z j := by
  unfold one
  rw [← sum_fiberwise_of_maps_to (g := fun r => U (X r)) hd]
  apply sum_congr rfl
  intro z _
  unfold localSum fibre values
  rw [mul_sum]
  apply sum_congr rfl
  intro r hr
  simp only [term, (mem_filter.mp hr).2]

theorem local_moments (h : ∀ z j, 3*j ≤ k → localSum s X z j = localSum t Y z j) :
    Moments s t X Y k := by
  intro i j w
  let D := s.image (fun r => U (X r)) ∪ t.image (fun r => U (Y r))
  rw [by_fibres s X (D:=D) (fun r hr => mem_union_left _ (mem_image_of_mem _ hr)),
      by_fibres t Y (D:=D) (fun r hr => mem_union_right _ (mem_image_of_mem _ hr))]
  exact sum_congr rfl (fun z _ => by rw [h z j (by omega)])

end Ultra
