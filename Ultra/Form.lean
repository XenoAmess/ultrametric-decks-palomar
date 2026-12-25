module

public import Ultra.Power

@[expose] public section

namespace Ultra

structure Ball where
  x : ℕ
  y : ℕ
  z : ℕ
  deriving DecidableEq, Repr

def Ball.size (a : Ball) := a.x + a.y + a.z

def Ball.valid (a : Ball) (m : ℕ) :=
  0 < a.x ∧ a.x ≤ a.y ∧ a.y ≤ a.z ∧ a.size = m

def Ball.u (a : Ball) := a.x * a.y + a.y * a.z + a.z * a.x

def Ball.v (a : Ball) := a.x * a.y * a.z

open Finset
abbrev Host := ℕ → Ball
abbrev FunB := Ball → ℤ
def U (a : Ball) : ℤ := a.u
def V (a : Ball) : ℤ := a.v
def good (s : Ids) (X : Host) (m : ℕ) := ∀ i ∈ s, (X i).valid m
def term (i j : ℕ) (a : Ball) : ℤ := U a ^ i * V a ^ j
def Moments (s t : Ids) (X Y : Host) (k : ℕ) :=
  ∀ i j, 2*i+3*j ≤ k → one s X (term i j) = one t Y (term i j)

inductive Form (m : ℕ) : ℕ → FunB → Prop
| mono (i j : ℕ) : Form m (2*i+3*j) (term i j)
| sub {n f g} : Form m n f → Form m n g → Form m n (fun a => f a - g a)
| add {n f g} : Form m n f → Form m n g → Form m n (fun a => f a + g a)
| smul (c : ℤ) {n f} : Form m n f → Form m n (fun a => c * f a)
| weaken {n d f g} : Form m n f → n ≤ d → (∀ a, a.valid m → f a = g a) → Form m d g

variable {m n d k : ℕ} {s t : Ids} {X Y : Host} {f g : FunB}

theorem Form.up (h : Form m n f) (e : n ≤ d) : Form m d f :=
  h.weaken e (fun _ _ => rfl)

theorem Form.agree (hf : Form m n f) (hx : good s X m) (hy : good t Y m)
    (h : Moments s t X Y k) (hn : n ≤ k) : one s X f = one t Y f := by
  induction hf with
  | mono i j => exact h i j hn
  | add _ _ ih il => simp only [one, sum_add_distrib] at *; rw [ih hn, il hn]
  | sub _ _ ih il => simp only [one, sum_sub_distrib] at *; rw [ih hn, il hn]
  | smul c _ ih => simp only [one, ← mul_sum] at *; rw [ih hn]
  | weaken h e eq ih =>
    exact (sum_congr rfl (fun i hi => (eq _ (hx i hi)).symm)).trans
      ((ih (e.trans hn)).trans (sum_congr rfl (fun i hi => eq _ (hy i hi))))

theorem Form.timesTerm (hf : Form m n f) (i j : ℕ) :
    Form m (n+(2*i+3*j)) (fun a => f a * term i j a) := by
  induction hf with
  | mono p q =>
    apply (Form.mono (m := m) (p+i) (q+j)).weaken (by omega)
    intro a _; simp only [term, pow_add]; ring
  | add _ _ h l => simpa only [add_mul] using h.add l
  | sub _ _ h l => simpa only [sub_mul] using h.sub l
  | smul c _ h => simpa only [mul_assoc] using h.smul c
  | weaken _ e eq h => exact h.weaken (by omega) (fun a ha => by rw [eq a ha])

theorem Form.mul (hf : Form m n f) (hg : Form m d g) :
    Form m (n+d) (fun a => f a * g a) := by
  induction hg with
  | mono p q => exact hf.timesTerm p q
  | add _ _ h l => simpa only [mul_add] using h.add l
  | sub _ _ h l => simpa only [mul_sub] using h.sub l
  | smul c _ h =>
    apply (h.smul c).weaken le_rfl
    intro a _; ring
  | weaken _ e eq h => exact h.weaken (by omega) (fun a ha => by rw [eq a ha])

abbrev ZF := ℤ → ℤ
def sym (f g h : ZF) (a : Ball) : ℤ :=
  f a.x * (g a.y * h a.z + g a.z * h a.y) +
  f a.y * (g a.z * h a.x + g a.x * h a.z) +
  f a.z * (g a.x * h a.y + g a.y * h a.x)

def pw (r : ℕ) : ZF := fun x => x^r
def ps (r : ℕ) (a : Ball) : ℤ := pw r a.x + pw r a.y + pw r a.z

theorem valid_size {a : Ball} (ha : a.valid m) :
    (m : ℤ) = a.x + (a.y : ℤ) + a.z := by
  rw [← ha.2.2.2]; simp [Ball.size]

theorem psForm (m r : ℕ) : Form m r (ps r) := by
  have hu : Form m 2 U := by exact (Form.mono (m:=m) 1 0).weaken (by decide) (by simp [term])
  have hv : Form m 3 V := by exact (Form.mono (m:=m) 0 1).weaken (by decide) (by simp [term])
  have hc (x : ℤ) (n : ℕ) : Form m n (fun _ => x) := by
    apply ((Form.mono (m:=m) 0 0).smul x).weaken (by omega)
    simp [term]
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 =>
      apply (hc 3 0).weaken le_rfl
      intro a _; simp [ps,pw]
    | 1 =>
      apply (hc m 1).weaken le_rfl
      intro a ha; simp [ps,pw,valid_size ha]
    | 2 =>
      apply ((hc ((m:ℤ)^2) 2).sub (hu.smul 2)).weaken le_rfl
      intro a ha; simp [ps,pw,U,Ball.u,valid_size ha]; ring
    | r+3 =>
      have a1 := ((ih (r+2) (by omega)).smul m).up (d:=r+3) (by omega)
      have a2 := ((ih (r+1) (by omega)).mul hu)
      have a3 := (ih r (by omega)).mul hv
      apply ((a1.sub a2).add a3).weaken le_rfl
      intro a ha
      simp [ps,pw,U,V,Ball.u,Ball.v,valid_size ha,pow_add]
      ring

theorem symForm (m i j k : ℕ) : Form m (i+j+k) (sym (pw i) (pw j) (pw k)) := by
  have p := psForm m
  have a := ((p i).mul (p j)).mul (p k)
  have b := (p (i+j)).mul (p k)
  have c := ((p (i+k)).mul (p j)).up (d:=i+j+k) (by omega)
  have d := ((p (j+k)).mul (p i)).up (d:=i+j+k) (by omega)
  apply ((((a.sub b).sub c).sub d).add ((p (i+j+k)).smul 2)).weaken le_rfl
  intro x _
  simp only [sym, ps, pw, pow_add]
  ring

end Ultra
