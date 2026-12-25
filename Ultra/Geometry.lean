module

public import Ultra.Minimum

@[expose] public section

namespace Ultra.Geo
open Finset
variable {I J : Type} [Fintype I] [Fintype J]

def bag {T : Type} (f : I → T) := (univ : Finset I).val.map f

theorem matching {T : Type} (f g : I → T) :
    bag f = bag g ↔ ∃ e : I ≃ I, ∀ i, g (e i) = f i := by
  classical
  have count (h : I → T) (x : T) : (bag h).count x = Fintype.card {i // h i = x} := by
    rw [bag,Multiset.count_map,Fintype.card_subtype,Finset.card,filter_val]
    simp only [eq_comm (a:=x)]
  rw [Multiset.ext]
  simp only [count]
  constructor
  · intro h
    let e := fun x => Classical.choice (Fintype.card_eq.mp (h x))
    exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩
  · rintro ⟨e,h⟩ x
    exact Fintype.card_congr (Equiv.subtypeEquiv e (by intro i; rw [h]))

theorem align {A B : I → Type} (e : (Σ i, A i) ≃ (Σ i, B i))
    (h : ∀ x y, (e x).1 = (e y).1 ↔ x.1 = y.1) :
    ∃ p : I ≃ I, ∀ x, (e x).1 = p x.1 := by
  classical
  let a := fun i => Nonempty (A i)
  let b := fun i => Nonempty (B i)
  let rep := fun i : {i // a i} => (⟨i.val,Classical.choice i.property⟩ : Σ i,A i)
  let f := fun i : {i // a i} => (⟨(e (rep i)).1,⟨(e (rep i)).2⟩⟩ : {j // b j})
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      exact Subtype.ext ((h (rep i) (rep j)).mp (congrArg Subtype.val hij))
    · rintro ⟨j,⟨y⟩⟩
      obtain ⟨x,hx⟩ := e.surjective ⟨j,y⟩
      let i : {i // a i} := ⟨x.1,⟨x.2⟩⟩
      refine ⟨i,Subtype.ext ?_⟩
      exact ((h (rep i) x).mpr rfl).trans (congrArg Sigma.fst hx)
  let q := Equiv.ofBijective f hf
  have hem : Fintype.card {i // ¬ a i} = Fintype.card {i // ¬ b i} := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,Fintype.card_congr q]
  obtain ⟨z⟩ := Fintype.card_eq.mp hem
  refine ⟨(Equiv.sumCompl a).symm.trans ((Equiv.sumCongr q z).trans (Equiv.sumCompl b)),?_⟩
  intro x
  have ax : a x.1 := ⟨x.2⟩
  simp only [Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos ax]
  exact (h x (rep ⟨_,ax⟩)).mpr rfl

noncomputable def piece {A : I → Type} (i : I) :
    A i ≃ {x : Σ j, A j // x.1 = i} where
  toFun x := ⟨⟨i,x⟩,rfl⟩
  invFun x := x.property ▸ x.val.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨j,x⟩,rfl⟩; rfl

omit [Fintype I] in
theorem restrictPiece {A B : I → Type} (e : (Σ i, A i) ≃ (Σ i, B i)) (p : I ≃ I)
    (h : ∀ x, (e x).1 = p x.1) (i : I) :
    ∃ f : A i ≃ B (p i), ∀ x, e ⟨i,x⟩ = ⟨p i,f x⟩ := by
  let g := Equiv.subtypeEquiv (p:=fun x => x.1 = i) (q:=fun y => y.1 = p i)
    e (by intro x; rw [h,p.injective.eq_iff])
  refine ⟨((piece i).trans g).trans (piece (p i)).symm,?_⟩
  intro x
  exact congrArg Subtype.val ((piece (p i)).apply_symm_apply (g (piece i x))).symm

abbrev Points (n : I → J → ℕ) := Σ i, Σ j, Fin (n i j)

noncomputable def distance {n : I → J → ℕ} (x y : Points n) : ℕ := by
  classical
  exact if x = y then 0 else if x.1 ≠ y.1 then 3 else if x.2.1 ≠ y.2.1 then 2 else 1

variable {n m : I → J → ℕ}

omit [Fintype I] [Fintype J] in
theorem levels (x y : Points n) :
    (distance x y = 0 ↔ x = y) ∧ (distance x y ≤ 2 ↔ x.1 = y.1) ∧
    (distance x y ≤ 1 ↔ x.1 = y.1 ∧ x.2.1 = y.2.1) ∧ distance x y ≤ 3 := by
  classical
  by_cases h : x = y
  · subst y; simp [distance]
  simp [distance,h]; split_ifs <;> simp_all

omit [Fintype I] [Fintype J] in
theorem metric (x y z : Points n) : distance x y = distance y x ∧
    distance x z ≤ max (distance x y) (distance y z) := by
  constructor
  · by_cases h : x = y
    · subst y; rfl
    by_cases g : x.1 = y.1
    · by_cases j : x.2.1 = y.2.1
      · simp [distance,h,Ne.symm h,g,j]
      · simp [distance,h,Ne.symm h,g,j,Ne.symm j]
    · simp [distance,h,Ne.symm h,g,Ne.symm g]
  · have step (k : ℕ) (u : distance x y ≤ k) (v : distance y z ≤ k) : distance x z ≤ k := by
      rcases (show k=0 ∨ k=1 ∨ k=2 ∨ 3 ≤ k by omega) with rfl|rfl|rfl|g
      · have a := (levels x y).1.mp (by omega)
        rwa [a]
      · rw [(levels x y).2.2.1] at u; rw [(levels y z).2.2.1] at v
        exact (levels x z).2.2.1.mpr ⟨u.1.trans v.1,u.2.trans v.2⟩
      · exact (levels x z).2.1.mpr (((levels x y).2.1.mp u).trans ((levels y z).2.1.mp v))
      · exact (levels x z).2.2.2.trans g
    exact step _ (le_max_left _ _) (le_max_right _ _)

def code (n : I → J → ℕ) := bag fun i => bag (n i)

theorem isometry : code n = code m ↔
    ∃ e : Points n ≃ Points m, ∀ x y, distance (e x) (e y) = distance x y := by
  classical
  unfold code
  rw [matching]
  constructor
  · rintro ⟨p,hp⟩
    choose q hq using fun i => (matching _ _).mp (hp i)
    let e : Points n ≃ Points m := Equiv.sigmaCongr p fun i =>
      Equiv.sigmaCongr (q i).symm fun j => finCongr (by rw [← hq,Equiv.apply_symm_apply])
    refine ⟨e,?_⟩
    rintro ⟨i,j,x⟩ ⟨u,v,y⟩
    unfold distance
    simp only [e.injective.eq_iff]
    change (if _ then _ else if p i ≠ p u then _ else if (q i).symm j ≠ (q u).symm v then _ else _) = _
    by_cases h : i = u
    · subst u; simp only [ne_eq,(q i).symm.injective.eq_iff]
    · simp [h]
  · rintro ⟨e,he⟩
    obtain ⟨p,hp⟩ := align e (by
      intro x y; rw [← (levels _ _).2.1,← (levels _ _).2.1,he])
    refine ⟨p,fun i => ?_⟩
    obtain ⟨f,hf⟩ := restrictPiece e p hp i
    obtain ⟨q,hq⟩ := align f (by
      intro x y
      have hh := he ⟨i,x⟩ ⟨i,y⟩
      rw [hf,hf] at hh
      have t := (levels (n:=m) ⟨p i,f x⟩ ⟨p i,f y⟩).2.2.1
      rw [hh,(levels _ _).2.2.1] at t
      simpa using t.symm)
    symm
    apply (matching _ _).mpr
    refine ⟨q,fun j => ?_⟩
    obtain ⟨w,_⟩ := restrictPiece f q hq j
    simpa using (Fintype.card_congr w).symm

theorem denominator (b m k : ℕ) (h : k ≤ b*m) :
    ((range (b*m)).powersetCard k).card = Nat.choose (b*m) k ∧ 0 < Nat.choose (b*m) k :=
  ⟨by rw [card_powersetCard,card_range],Nat.choose_pos h⟩
end Ultra.Geo
