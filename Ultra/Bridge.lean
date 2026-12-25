module

public import Ultra.Sound

@[expose] public section
namespace Ultra.Sieve
open Check

def firstKey : Bag → ℕ
  | .leaf u _ => u
  | .pair l _ => firstKey l

def seek (u : ℕ) : Bag → List ℕ
  | .leaf k vs => if u = k then vs else []
  | .pair l r => if u < firstKey r then seek u l else seek u r

def fits (S : Bag) : Tree → Bool
  | .nil => true
  | .node u vs l r =>
    (vs.length ≤ 1 || vs == seek u S) && fits S l && fits S r

theorem fits_lookup {S : Bag} {T : Tree} (h : fits S T = true) (u : ℕ) :
    (lookup T u).length ≤ 1 ∨ lookup T u = seek u S := by
  induction T with
  | nil => simp [lookup]
  | node k vs l r il ir =>
    simp [fits] at h
    rw [lookup]; split_ifs with e
    · subst k; exact h.1.1
    · exact il h.1.2
    · exact ir h.2

theorem from_seek {S : Bag} {u x y : ℕ} (hx : x ∈ seek u S) (hy : y ∈ seek u S)
    (lt : y < x) : Inside (key u x y) S := by
  induction S with
  | leaf k vs =>
    by_cases h : u = k
    · subst k; simp [seek] at hx hy
      exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr
        ⟨y,List.mem_filter.mpr ⟨hy,decide_eq_true lt⟩,rfl⟩⟩
    · simp [seek,h] at hx
  | pair l r il ir =>
    rw [seek] at hx hy
    split at hx <;> rename_i h
    · simp only [h,↓reduceIte] at hy; exact Or.inl (il hx hy)
    · simp only [h,↓reduceIte] at hy; exact Or.inr (ir hx hy)

def Entry (m : ℕ) (u x : ℤ) : Prop :=
  ∃ a : Ball, a.valid m ∧ U a = u ∧ V a = x

def NoMix (m : ℕ) := ∀ {u v w a b c d e f : ℤ},
  Entry m u a → Entry m u b → Entry m v c → Entry m v d →
  Entry m w e → Entry m w f → b < a → d < c → f < e →
  a-b+(c-d) = e-f → u*(a-b)+v*(c-d) = w*(e-f) →
  a^2-b^2+(c^2-d^2) = e^2-f^2 → u = v

theorem in_table {m : ℕ} {S : Bag} {T : Tree} (cov : cover m T = true)
    (ft : fits S T = true) {u a b : ℤ} (ha : Entry m u a) (hb : Entry m u b)
    (lt : b < a) : ∃ x : Key, Inside x S ∧ (x.u:ℤ) = u ∧ (x.d:ℤ) = a-b ∧
      (x.e:ℤ) = a^2-b^2 := by
  obtain ⟨x,hx,rfl,rfl⟩ := ha
  obtain ⟨y,hy,hu,rfl⟩ := hb
  have eq : y.u = x.u := by exact_mod_cast (show (y.u:ℤ) = x.u from hu)
  have p := covered cov hx
  have q := covered cov hy
  rw [eq] at q
  have vy : y.v < x.v := by exact_mod_cast (show (y.v:ℤ) < x.v from lt)
  rcases fits_lookup ft x.u with h|h
  · generalize lookup T x.u = vs at p q h
    match vs with
    | [] => simp at p
    | [_] => simp at p q; omega
    | _::_::_ => simp at h
  rw [h] at p q
  refine ⟨_, from_seek p q vy,rfl,?_,?_⟩
  · simp [key,V,Int.ofNat_sub vy.le]
  · have v2 := Nat.mul_le_mul vy.le vy.le
    simp [key,V,Int.ofNat_sub v2,pow_two]

theorem certificate {m : ℕ} {T : Tree} {S : Bag} {L : Plan}
    (v : Valid L) (cov : cover m T = true) (ft : fits S T = true)
    (runOK : run L (total L S) S (fun _ => 0) = true) : NoMix m := by
  intro u w z a b c d e f ha hb hc hd he hf h1 h2 h3 e1 e2 e3
  obtain ⟨x,hx,rfl,p,q⟩ := in_table cov ft ha hb h1
  obtain ⟨y,hy,rfl,r,s⟩ := in_table cov ft hc hd h2
  obtain ⟨i,hi,rfl,j,k⟩ := in_table cov ft he hf h3
  rw [← p,← r,← j] at e1 e2
  rw [← q,← s,← k] at e3
  have t : Matches x y i := by
    refine ⟨?_,?_,?_⟩ <;> first | exact_mod_cast e1 | exact_mod_cast e2 | exact_mod_cast e3
  exact_mod_cast run_sound v runOK hx hy hi t

end Ultra.Sieve
