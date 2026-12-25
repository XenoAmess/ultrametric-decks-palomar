module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Ultra.Fibres

@[expose] public section
namespace Ultra
open Finset

variable {m k : ℕ} {s t : Ids} {X Y : Host}

/-- Eliminate a node by multiplying by the corresponding linear factor. -/
theorem separate (D : Finset ℤ) (f : ℤ → ℤ)
    (h : ∀ i < D.card, ∑ z ∈ D, z^i * f z = 0) :
    ∀ z ∈ D, f z = 0 := by
  induction D using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a D ha ih =>
    have p : ∀ z ∈ D, (z-a)*f z = 0 := by
      apply ih (fun z => (z-a)*f z)
      intro i hi
      have e (z : ℤ) : z^i * ((z-a)*f z) = z^(i+1)*f z - a * (z^i*f z) := by ring
      simp only [e, sum_sub_distrib, ← mul_sum]
      have u := h i (by rw [card_insert_of_notMem ha]; omega)
      have v := h (i+1) (by rw [card_insert_of_notMem ha]; omega)
      rw [sum_insert ha] at u v
      linear_combination v - a*u
    have zero : ∀ z ∈ D, f z = 0 := by
      intro z hz
      exact (mul_eq_zero.mp (p z hz)).resolve_left
        (sub_ne_zero.mpr (by intro he; exact ha (he ▸ hz)))
    intro z hz
    rcases mem_insert.mp hz with rfl | h'
    · have e := h 0 (by simp [ha])
      rw [sum_insert ha, sum_eq_zero (fun x hx => by rw [zero x hx,mul_zero])] at e
      simpa using e
    · exact zero z h'

def Nodes (s t : Ids) (X Y : Host) :=
  s.image (fun r => U (X r)) ∪ t.image (fun r => U (Y r))

noncomputable def changed (s t : Ids) (X Y : Host) : Finset ℤ := by
  classical
  exact (Nodes s t X Y).filter (fun z => mult s X z ≠ mult t Y z)

theorem mem_changed (z : ℤ) :
    z ∈ changed s t X Y ↔ mult s X z ≠ mult t Y z := by
  classical
  unfold changed
  rw [mem_filter, and_iff_right_of_imp]
  intro h
  by_contra hn
  simp [Nodes] at hn
  apply h
  have em (r : Ids) (Z : Host) (hz : ∀ a ∈ r, U (Z a) ≠ z) :
      fibre r Z z = ∅ := by
    ext i; simp [fibre]; exact hz i
  simp [mult,em s X hn.1,em t Y hn.2,hist,funext_iff]

theorem isolate (h : Moments s t X Y k) (j : ℕ)
    (hw : ∀ i < (changed s t X Y).card, 2*i+3*j ≤ k) :
    ∀ z ∈ changed s t X Y, localSum s X z j = localSum t Y z j := by
  classical
  let D := Nodes s t X Y
  let C := changed s t X Y
  have sub : C ⊆ D := filter_subset _ _
  have e : ∀ i < C.card, ∑ z ∈ C, z^i * (localSum s X z j - localSum t Y z j) = 0 := by
    intro i hi
    rw [sum_subset sub (by
      intro z _ hz
      have eq := local_eq (not_not.mp (mt (mem_changed z).mpr hz)) j
      rw [eq,sub_self,mul_zero])]
    simp only [mul_sub,sum_sub_distrib]
    rw [← by_fibres s X (D:=D) (fun r hr => mem_union_left _ (mem_image_of_mem _ hr)),
        ← by_fibres t Y (D:=D) (fun r hr => mem_union_right _ (mem_image_of_mem _ hr)),
        h i j (hw i hi), sub_self]
  exact fun z hz => sub_eq_zero.mp (separate C _ e z hz)

theorem obstruction (h : Moments s t X Y k)
    (hs : ∀ z, (fibre s X z).card = (fibre t Y z).card)
    (ne : ¬ Iso s t X Y) :
    ∃ z ∈ changed s t X Y,
      (changed s t X Y).card * (fibre s X z).card ≤ s.card ∧
      k + 2 < 2*(changed s t X Y).card + 3*(fibre s X z).card := by
  let C := changed s t X Y
  have non : C.Nonempty := by
    by_contra hn
    exact ne (fun z => by
      by_contra hz; exact hn ⟨z,(mem_changed z).mpr hz⟩)
  obtain ⟨z,hz,least⟩ := exists_min_image C (fun z => (fibre s X z).card) non
  refine ⟨z,hz,?_,?_⟩
  · calc
      C.card * (fibre s X z).card = ∑ _ ∈ C, (fibre s X z).card := by simp
      _ ≤ ∑ a ∈ C, (fibre s X a).card := sum_le_sum least
      _ = (s.filter fun i => U (X i) ∈ C).card := by
        simpa [fibre] using sum_fiberwise_eq_sum_filter s C (fun i => U (X i)) (fun _ => (1:ℕ))
      _ ≤ _ := card_filter_le _ _
  · by_contra! hw
    apply (mem_changed z).mp hz
    apply funext
    apply powers_hist (X:=values X) (Y:=values Y) rfl (hs z).symm
    intro j hj
    exact isolate h j (by intro i hi; omega) z hz

/-- At most one fibre can change above the mixed threshold. -/
theorem only_one (he : s.card = t.card) (hk : 2*s.card+1 ≤ k) (h : Moments s t X Y k) :
    (changed s t X Y).card ≤ 1 := by
  by_contra! hh
  have ne : ¬ Iso s t X Y := by
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < (changed s t X Y).card)
    exact fun e => (mem_changed _).mp hz (e z)
  obtain ⟨z,hz,r,q⟩ := obstruction h (same_size he (by omega) h) ne
  have pos : 0 < (fibre s X z).card := by
    by_contra! e
    have eq := same_size he (by omega) h z
    have a := card_eq_zero.mp (show (fibre s X z).card = 0 by omega)
    have b := card_eq_zero.mp (show (fibre t Y z).card = 0 by omega)
    exact (mem_changed z).mp hz (by simp [mult,a,b,hist,funext_iff])
  nlinarith [Nat.mul_le_mul hh pos]

theorem high_iff (hx : good s X m) (hy : good t Y m) (he : s.card = t.card)
    (hk : 2*s.card+1 ≤ k) (hn : k ≤ s.card*m) :
    Deck s t X Y k ↔ ∀ z j, 3*j ≤ k → localSum s X z j = localSum t Y z j := by
  rw [deck_iff hx hy he hn]
  refine ⟨?_,local_moments⟩
  intro h z j hj
  have n := only_one he hk h
  by_cases e : mult s X z = mult t Y z
  · exact local_eq e j
  · exact isolate h j (by intro i hi; omega) z ((mem_changed _).mpr e)

theorem full (hx : good s X m) (hy : good t Y m) (he : s.card = t.card)
    (hb : 1 ≤ s.card) (hm : 3 ≤ m) (e : Deck s t X Y (3*s.card)) :
    Iso s t X Y := by
  have f := (high_iff hx hy he (by omega : 2*s.card+1 ≤ 3*s.card)
    (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hm)).mp e
  intro z
  have p := f z 0 (by omega)
  simp [localSum] at p
  apply funext
  apply powers_hist (X:=values X) (Y:=values Y) rfl p.symm
  intro j hj
  exact f z j (by have : (fibre s X z).card ≤ s.card := card_filter_le _ _; omega)

end Ultra
