module

public import Ultra.Sieve

@[expose] public section
namespace Ultra.Sieve
open Check

def Valid (L : Plan) :=
  0 < L.p ∧ ∀ r ∈ L.modes, 0 < r.t ∧ r.t ≤ 2^6

theorem fold_bit {p e n i : ℕ} (_hp : 0 < p) (hi : i < p*2^e)
    (h : n.testBit i = true) : (fold p n e).testBit (i%p) = true := by
  induction e generalizing n i with
  | zero =>
    simp at hi
    rwa [fold,Nat.mod_eq_of_lt hi]
  | succ e ih =>
    rw [fold]
    rw [pow_succ,← mul_assoc] at hi
    by_cases he : i < p * 2^e
    · apply ih he; simp [h]
    · have sm : i - p * 2^e < p * 2^e := by omega
      have eq : i = (i - p * 2^e) + p * 2^e := by omega
      have md : i%p = (i - p*2^e)%p := by
        conv => lhs; rw [eq]
        simp
      rw [md]
      apply ih sm
      rw [Nat.testBit_or,Nat.testBit_shiftRight, Nat.add_sub_of_le (by omega : p*2^e ≤ i)]
      simp [h]

theorem dot_match {a b c : Key} (h : Matches a b c) (f : Map3) :
    dot f a + dot f b = dot f c := by
  unfold dot
  rw [← h.2.1, ← h.1, ← h.2.2]; ring

theorem code_match {L : Plan} (v : Valid L) {r : Mode} (hr : r ∈ L.modes)
    {a b c : Key} (h : Matches a b c) :
    code L r a + code L r b = code L r c ∨
    code L r a + code L r b = L.p*r.t + code L r c := by
  have hp := Nat.mul_pos v.1 (v.2 _ hr).1
  have f : (code L r a + code L r b) % (L.p*r.t) = code L r c := by
    unfold code
    rw [Nat.add_mod_mod, Nat.mod_add_mod]
    rw [← dot_match h, ← dot_match h r.extra]
    congr 1; ring
  by_cases ha : code L r a + code L r b < L.p*r.t
  · exact .inl ((Nat.mod_eq_of_lt ha).symm.trans f)
  right
  have bd (x : Key) : code L r x < L.p*r.t := Nat.mod_lt _ hp
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by have := bd a; have := bd b; omega)] at f
  omega

def Has (L : Plan) (f : Flags) (a : Key) :=
  ∀ r ∈ L.modes, (f r).testBit (code L r a) = true

theorem bit_remains {L : Plan} (v : Valid L) {T : Bag} {past : Flags} {r : Mode}
    (hr : r ∈ L.modes) {a b c : Key} (h : Matches a b c)
    (hb : Has L past b) (hc : Has L (flags L · T) c) :
    (possible L past (total L T) a r).testBit (low L b) = true := by
  have eq : low L b = code L r b % L.p := by
    simp [low,code,Nat.mod_mod_of_dvd _ (dvd_mul_right L.p r.t)]
  rw [eq]
  apply fold_bit v.1
  · exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.mul_pos v.1 (v.2 _ hr).1))
      (Nat.mul_le_mul_left _ (v.2 _ hr).2)
  rw [Nat.testBit_and, Nat.testBit_shiftRight,hb _ hr, Bool.true_and]
  have p : (flags L r T).testBit (code L r c) = true := hc r hr
  rcases code_match v hr h with e | e
  · simp [total,e,p]
  · simp [total,e,Nat.testBit_shiftLeft,p]

theorem rejected {L : Plan} (v : Valid L) {T : Bag} {past : Flags}
    {a b c : Key} (h : Matches a b c) (hb : Has L past b) (hc : Has L (flags L · T) c)
    (rs : List Mode) (sub : ∀ r ∈ rs, r ∈ L.modes) (n : ℕ)
    (i : n.testBit (low L b) = true) : reject L past (total L T) a rs n = false := by
  induction rs generalizing n with
  | nil =>
    have ne : n ≠ 0 := by intro hn; simp [hn] at i
    simp [reject, ne]
  | cons r rs ih =>
    have ne : n ≠ 0 := by intro hn; simp [hn] at i
    simp only [reject,beq_eq_false_iff_ne.mpr ne,Bool.false_or]
    apply ih (fun j hj => sub j (List.mem_cons_of_mem _ hj))
    rw [Nat.testBit_and, i,bit_remains v (sub _ (by simp)) h hb hc]; rfl

def Inside (a : Key) : Bag → Prop
  | .leaf u vs => a ∈ block u vs
  | .pair l r => Inside a l ∨ Inside a r

theorem marked (L : Plan) (r : Mode) {a : Key} {V : List Key} (ha : a ∈ V) :
    (mark L r V).testBit (code L r a) = true := by
  induction V with
  | nil => simp at ha
  | cons x V ih =>
    rcases List.mem_cons.mp ha with rfl | hx
    · simp [mark,Nat.one_shiftLeft]
    · specialize ih hx; unfold mark at *
      simp [ih]

theorem inside_has (L : Plan) {T : Bag} {a : Key} (ha : Inside a T) :
    Has L (flags L · T) a := by
  intro r hr
  induction T with
  | leaf => exact marked L r ha
  | pair l h il ir =>
    change (flags L r (.pair l h)).testBit (code L r a) = true
    rw [flags,Nat.testBit_or]
    rcases ha with ha|ha
    · simp [il ha]
    · simp [ir ha]

theorem run_past {L : Plan} (v : Valid L) {T S : Bag} {past : Flags}
    (goodRun : run L (total L T) S past = true) {a b c : Key} (ha : Inside a S)
    (hb : Has L past b) (hc : Inside c T) (h : Matches a b c) : False := by
  induction S generalizing past with
  | leaf u vs =>
    rw [run] at goodRun
    have p := List.all_eq_true.mp goodRun a ha
    have e := rejected v h hb (inside_has L hc) L.modes (by simp) ((1 <<< L.p)-1)
      (by simp [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,low,Nat.mod_lt _ v.1])
    rw [e] at p; contradiction
  | pair l t il it =>
    rw [run, Bool.and_eq_true] at goodRun
    rcases ha with ha|ha
    · exact il goodRun.1 ha hb
    · exact it goodRun.2 ha (fun r hr => by simp [add,hb r hr])

theorem run_sound {L : Plan} (v : Valid L) {T S : Bag} {past : Flags}
    (goodRun : run L (total L T) S past = true) {a b c : Key}
    (ha : Inside a S) (hb : Inside b S) (hc : Inside c T) (h : Matches a b c) :
    a.u = b.u := by
  induction S generalizing past with
  | leaf u vs =>
    have aux (x : Key) (hx : Inside x (.leaf u vs)) : x.u = u := by
      simp [Inside,block] at hx
      obtain ⟨_,_,_,_,_,rfl⟩ := hx; rfl
    rw [aux _ ha,aux _ hb]
  | pair l t il it =>
    rw [run, Bool.and_eq_true] at goodRun
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact il goodRun.1 ha hb
    · have f : Matches b a c := by simpa [Matches,add_comm] using h
      exact (run_past v goodRun.2 hb
        (fun r hr => by simp [add,show (flags L r l).testBit _ = true from inside_has L ha r hr]) hc f).elim
    · exact (run_past v goodRun.2 ha
        (fun r hr => by simp [add,show (flags L r l).testBit _ = true from inside_has L hb r hr]) hc h).elim
    · exact it goodRun.2 ha hb

end Ultra.Sieve
