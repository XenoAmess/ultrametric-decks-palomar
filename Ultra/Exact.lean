module

public import Ultra.Endpoints

@[expose] public section
namespace Ultra
open Finset

theorem leastChanged {s t : Ids} {X Y : Host} {m k : ℕ}
    (hx : good s X m) (hy : good t Y m) (he : s.card = t.card)
    (hk : 2*s.card ≤ k) (hn : k ≤ s.card*m) (h : Cards.Subsets s t X Y k)
    {z : ℤ} (hz : z ∈ changed s t X Y)
    (least : ∀ q ∈ changed s t X Y, (fibre s X z).card ≤ (fibre s X q).card) :
    (∀ q, (fibre s X q).card = (fibre t Y q).card) ∧
    (changed s t X Y).card * (fibre s X z).card ≤ s.card ∧
    k + 2 < 2*(changed s t X Y).card + 3*(fibre s X z).card := by
  have e := (Cards.subset_moments hx hy he hn).mp h
  have hs := same_size he hk e
  obtain ⟨q,hq,bound,_⟩ := obstruction e hs (fun g => (mem_changed z).mp hz (g z))
  refine ⟨hs,le_trans (Nat.mul_le_mul_left _ (least q hq)) bound,?_⟩
  by_contra! hw
  apply (mem_changed z).mp hz
  apply funext
  apply powers_hist (X:=values X) (Y:=values Y) rfl (hs z).symm
  intro j hj
  exact isolate e j (by intro i hi; omega) z hz

theorem affineMoments {s t : Ids} {X Y : Host} {k : ℕ} (h : Moments s t X Y k)
    (a b c d : ℤ) (i j : ℕ) (w : 2*i+3*j ≤ k) :
    one s X (fun x => (U x+a)^i*(b*V x+c*U x+d)^j) =
    one t Y (fun x => (U x+a)^i*(b*V x+c*U x+d)^j) := by
  have aux (p q r l : ℕ) (g : 2*(p+r)+3*(q+l) ≤ k) :
      one s X (fun x => term p q x * (U x+a)^r * (b*V x+c*U x+d)^l) =
      one t Y (fun x => term p q x * (U x+a)^r * (b*V x+c*U x+d)^l) := by
    induction l generalizing p q with
    | zero =>
      simp only [pow_zero,mul_one]
      induction r generalizing p with
      | zero => simpa using h p q (by omega)
      | succ r ih =>
        have eq (x : Ball) : term p q x*(U x+a)^(r+1) =
            term (p+1) q x*(U x+a)^r + a*(term p q x*(U x+a)^r) := by
          unfold term; ring
        unfold one at *
        simp only [eq,sum_add_distrib,← mul_sum,ih p (by omega),ih (p+1) (by omega)]
    | succ l ih =>
      have eq (x : Ball) :
          term p q x*(U x+a)^r*(b*V x+c*U x+d)^(l+1) =
          b*(term p (q+1) x*(U x+a)^r*(b*V x+c*U x+d)^l) +
          c*(term (p+1) q x*(U x+a)^r*(b*V x+c*U x+d)^l) +
          d*(term p q x*(U x+a)^r*(b*V x+c*U x+d)^l) := by
        unfold term; ring
      unfold one at *
      simp only [eq,sum_add_distrib,← mul_sum,ih p q (by omega),ih (p+1) q (by omega),
        ih p (q+1) (by omega)]
  simpa [term] using aux 0 0 i j (by omega)

theorem newWeight (i j : ℕ) : 2*i+3*j = 7 ↔ i = 2 ∧ j = 1 := by omega

theorem internalNode {u v w a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (lt : u < v) (h : u*a+v*b=w*(a+b)) : u < w ∧ w < v := by
  constructor
  · apply lt_of_mul_lt_mul_right _ (by omega : 0 ≤ a+b)
    rw [← h,mul_add]; exact add_lt_add_right (mul_lt_mul_of_pos_right lt hb) _
  · apply lt_of_mul_lt_mul_right _ (by omega : 0 ≤ a+b)
    rw [← h,mul_add v]; exact add_lt_add_left (mul_lt_mul_of_pos_right lt ha) _

theorem endpointRanges (m : ℕ) (h : 9 ≤ m) (hi : m ≤ 512) :
    ((m%3 = 0 → ((m < 156 ↔ 9 ≤ m ∧ m ≤ 153) ∧ (156 ≤ m ↔ 156 ≤ m ∧ m ≤ 510))) ∧
     (m%3 = 1 → ((m < 409 ↔ 10 ≤ m ∧ m ≤ 406) ∧ (409 ≤ m ↔ 409 ≤ m ∧ m ≤ 511))) ∧
     (m%3 = 2 → ((m < 488 ↔ 11 ≤ m ∧ m ≤ 485) ∧ (488 ≤ m ↔ 488 ≤ m ∧ m ≤ 512)))) := by
  omega

end Ultra
