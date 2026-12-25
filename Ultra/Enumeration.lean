module

public import Ultra.Minimum
public import Mathlib.Data.Sym.Card

@[expose] public section

namespace Ultra
open Finset
variable {b m k r : ℕ}

theorem upper_test (h : MinimumSubsets b m r) (hk : 2*b+1 ≤ k) (hn : k ≤ b*m) :
    r ≤ k ↔ LocalFree b m (k/3) := by
  rw [← local_criterion hk hn]
  rw [minimum_iff] at h
  exact ⟨fun g => monotone h.2.2.1 g hn, fun g => by
    by_contra! p
    exact h.2.2.2 k (by omega) p g⟩

theorem divisible (h : MinimumSubsets b m r) (hr : 2*b+1 < r) : 3 ∣ r := by
  by_contra f
  have p : LocalFree b m (r/3) := (upper_test h (by omega : 2*b+1 ≤ r) h.2.1).mp le_rfl
  rw [show r/3 = (r-1)/3 by omega] at p
  have := (upper_test h (by omega : 2*b+1 ≤ r-1) (by have := h.2.1; omega)).mpr p
  omega

theorem extreme (hb : 2 ≤ b) (hm : 3 ≤ m) :
    MinimumSubsets b m (3*b) ↔ ¬ LocalFree b m (b-1) := by
  have g : 3*b ≤ b*m := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hm
  rw [minimum_iff, ← show (3*b-1)/3 = b-1 by omega,
    ← local_criterion (by omega : 2*b+1 ≤ 3*b-1) (by omega : 3*b-1 ≤ b*m)]
  exact ⟨fun h => h.2.2.2 _ (by omega) (by omega),
    minimum_of_pred (by omega) g (universal (by omega) hm)⟩

theorem fixed_size (hb : 2 ≤ b) (hm : 3 ≤ m) :
    Distinguishes b m (max 1 (m-3)) ∧ (m ≤ 4 → MinimumSubsets b m 1) ∧
    (5 ≤ m → 2^(m-4) ≤ b → MinimumSubsets b m (m-3)) := by
  have bd : m ≤ b*m := by simpa using Nat.mul_le_mul_right m (show 1 ≤ b by omega)
  have f : Recovers b m (max 1 (m-3)) := by
    intro s t X Y es et hx hy e
    exact cap hx hy (es.trans et.symm) (by rw [es]; omega) (by omega) e
  refine ⟨(distinguishes_iff _ _ _).mpr f, fun h => ?_,fun h g =>
    (minimum_iff _ _ _).mpr (saturation h g)⟩
  rw [minimum_iff]
  rw [show max 1 (m-3) = 1 by omega] at f
  exact ⟨by decide,by omega,f,by intros; omega⟩

theorem two_subsets (d : ℕ) : MinimumSubsets 2 (27+3*d) 6 :=
  (minimum_iff _ _ _).mpr (two_exact d)

def rowSet (m : ℕ) : Finset Ball :=
  ((range (m+1) ×ˢ range (m+1)).filter (fun a =>
    0 < a.1 ∧ a.1 ≤ a.2 ∧ a.1 + 2*a.2 ≤ m)).image fun a => ⟨a.1,a.2,m-a.1-a.2⟩

theorem legal (a : Ball) : a ∈ rowSet m ↔ a.valid m := by
  rcases a with ⟨x,y,z⟩
  simp [rowSet,Ball.valid,Ball.size]
  constructor
  · intro h; omega
  · intro h; omega

abbrev Catalogue (b m : ℕ) := Sym ↥(rowSet m) b

def entries (w : Catalogue b m) := w.val.map Subtype.val

def vector (k : ℕ) (w : Catalogue b m) (i j : ℕ) :=
  if 2*i+3*j ≤ k then ((entries w).map (term i j)).sum else 0

noncomputable def distinctVectors (b m k : ℕ) : ℕ := by
  classical
  exact (univ.image (vector (b:=b) (m:=m) k)).card

def encodeRows {s : Ids} {X : Host} (hs : s.card = b) (hx : good s X m) :
    Catalogue b m :=
  Sym.mk (s.val.attach.map (fun i => (⟨X i.val,(legal _).mpr (hx _ i.property)⟩ : ↥(rowSet m))))
    (by rw [Multiset.card_map,← Finset.attach_val]; change s.attach.card = _; rwa [card_attach])

theorem entries_encode {s : Ids} {X : Host} (hs : s.card = b) (hx : good s X m) :
    entries (encodeRows hs hx) = s.val.map X := by
  change Multiset.map Subtype.val (Multiset.map _ _) = _
  rw [Multiset.map_map]
  exact (Multiset.map_map X Subtype.val s.val.attach).symm.trans (by rw [Multiset.attach_map_val])

theorem listRows (w : Catalogue b m) :
    ∃ X : Host, good (range b) X m ∧ entries w = (range b).val.map X := by
  let l := (entries w).toList
  have len : l.length = b := by simp [l,entries]
  let X := fun i : ℕ => l.getD i ⟨0,0,0⟩
  have eq : entries w = (range b).val.map X := by
    rw [range_val,← Multiset.coe_range,Multiset.map_coe]
    have g : (List.range b).map X = l := by
      apply List.ext_getElem (by simp [len])
      intro i _ h
      simp [X,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
    rw [g]; exact (Multiset.coe_toList _).symm
  refine ⟨X,?_,eq⟩
  intro i hi
  have p : X i ∈ entries w := by rw [eq]; exact Multiset.mem_map.mpr ⟨i,hi,rfl⟩
  obtain ⟨a,_,h⟩ := Multiset.mem_map.mp p
  exact (legal _).mp (h ▸ a.property)

theorem entries_eq {s t : Ids} {X Y : Host} (hx : good s X m) (hy : good t Y m) :
    s.val.map X = t.val.map Y ↔ Iso s t X Y := by
  rw [iso_hist hx hy,Multiset.ext]
  simp only [Multiset.count_map,Finset.card,filter_val,eq_comm (a:=_) (b:=X _),
    eq_comm (a:=_) (b:=Y _)]

theorem vector_eq {s t : Ids} {X Y : Host} {w z : Catalogue b m}
    (e : entries w = s.val.map X) (f : entries z = t.val.map Y) :
    vector k w = vector k z ↔ Moments s t X Y k := by
  simp only [funext_iff,vector,e,f,Multiset.map_map,Moments,one,sum_eq_multiset_sum,
    Function.comp_def]
  constructor
  · intro h i j hj; simpa [hj] using h i j
  · intro h i j; split <;> first | apply h; assumption | rfl

theorem enumeration (hn : k ≤ b*m) :
    distinctVectors b m k = Nat.choose ((rowSet m).card+b-1) b ↔ Recovers b m k := by
  classical
  have size : (univ : Finset (Catalogue b m)).card = Nat.choose ((rowSet m).card+b-1) b := by
    rw [card_univ,Sym.card_sym_eq_choose,Fintype.card_coe]
  unfold distinctVectors
  rw [← size,card_image_iff]
  constructor
  · intro h s t X Y hs ht hx hy d
    have e := entries_encode hs hx
    have f := entries_encode ht hy
    have p := h (mem_univ _) (mem_univ _) ((vector_eq e f).mpr
      ((deck_iff hx hy (hs.trans ht.symm) (by rwa [hs])).mp d))
    apply (entries_eq hx hy).mp
    rw [← e,← f,p]
  · intro h w _ z _ eq
    obtain ⟨X,hx,e⟩ := listRows w
    obtain ⟨Y,hy,f⟩ := listRows z
    have p := h (card_range b) (card_range b) hx hy
      (moments_deck hx hy ((vector_eq e f).mp eq))
    apply Sym.ext
    apply Multiset.map_injective (f:=@Subtype.val Ball (· ∈ rowSet m)) Subtype.val_injective
    exact e.trans (((entries_eq hx hy).mpr p).trans f.symm)

theorem algorithm (hb : 2 ≤ b) (hm : 3 ≤ m) :
    ∃ r, MinimumSubsets b m r ∧ r ≤ min (3*b) (max 1 (m-3)) ∧
      IsLeast {k | 0 < k ∧ distinctVectors b m k = Nat.choose ((rowSet m).card+b-1) b} r := by
  classical
  have bd : m ≤ b*m := by simpa using Nat.mul_le_mul_right m (show 1 ≤ b by omega)
  have hd : 3*b ≤ b*m := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hm
  have ex : ∃ k, 0 < k ∧ Recovers b m k := ⟨_,by omega,universal (by omega) hm⟩
  let r := Nat.find ex
  have hr : 0 < r ∧ Recovers b m r := Nat.find_spec ex
  have u : r ≤ 3*b := Nat.find_min' ex ⟨by omega,universal (by omega) hm⟩
  have v : r ≤ max 1 (m-3) := Nat.find_min' ex ⟨by omega,
    (distinguishes_iff _ _ _).mp (fixed_size hb hm).1⟩
  refine ⟨r,(minimum_iff _ _ _).mpr ⟨hr.1,by omega,hr.2,?_⟩,le_min u v,
    ⟨hr.1,(enumeration (by omega : r ≤ b*m)).mpr hr.2⟩,?_⟩
  · intro j hj lt recov; exact Nat.find_min ex lt ⟨hj,recov⟩
  · intro k hk; by_contra! lt
    exact Nat.find_min ex lt ⟨hk.1,(enumeration (by omega : k ≤ b*m)).mp hk.2⟩

theorem smallCounts : (rowSet 3).card = 1 ∧ (rowSet 4).card = 1 ∧
    (rowSet 5).card = 2 ∧ (rowSet 6).card = 3 ∧ (rowSet 7).card = 4 ∧
    (rowSet 8).card = 5 ∧ distinctVectors 3 5 2 = 4 ∧ distinctVectors 3 6 3 = 10 ∧
    distinctVectors 3 7 3 = 20 ∧ distinctVectors 3 8 4 = 35 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,?_,?_,?_,?_⟩
  · exact (enumeration (by decide : 2 ≤ 3*5)).mpr tiny5.2.2.1
  · exact (enumeration (by decide : 3 ≤ 3*6)).mpr tiny6.2.2.1
  · exact (enumeration (by decide : 3 ≤ 3*7)).mpr tiny7.2.2.1
  · exact (enumeration (by decide : 4 ≤ 3*8)).mpr tiny8.2.2.1
end Ultra
