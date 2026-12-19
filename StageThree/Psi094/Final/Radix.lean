import Psi094.Final.FixedDisk

namespace Psi094.Final.Eval.Fourier
open Buthe.StageTwo.Opt.OSBridge
set_option autoImplicit false
set_option maxHeartbeats 2200000

abbrev size (d : ℕ) := 2^d

theorem size_pos (d : ℕ) : 0 < size d := pow_pos (by decide) _

noncomputable def angle (d m : ℕ) : ℝ := 2*Real.pi*m/size d
noncomputable def root (d m : ℕ) : ℂ := expI (angle d m)

theorem root_norm (d m : ℕ) : ‖root d m‖ = 1 := norm_expI _

private theorem period (m : ℕ) : expI (2*Real.pi*m) = 1 := by
  unfold expI
  push_cast
  rw [show Complex.I * (2 * (Real.pi:ℂ) * m) = (m:ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]

theorem root_mod (d m : ℕ) : root d (m % size d) = root d m := by
  have h := congrArg (fun x : ℕ => (x:ℝ)) (Nat.mod_add_div m (size d))
  simp only [Nat.cast_add,Nat.cast_mul] at h
  have hp : (0:ℝ) < size d := by exact_mod_cast size_pos d
  have e : angle d m = angle d (m % size d) + 2*Real.pi*(↑(m/size d):ℝ) := by
    unfold angle
    field_simp
    exact h.symm
  unfold root
  rw [e,expI_add,period,mul_one]

theorem root_sq (d m : ℕ) : root (d+1) m * root (d+1) m = root d m := by
  unfold root
  rw [← expI_add]
  congr 1
  unfold angle size
  push_cast
  rw [pow_succ]
  ring

theorem root_double (d m : ℕ) : root (d+1) (2*m) = root d m := by
  unfold root angle size
  push_cast
  rw [pow_succ]
  congr 1
  ring

def unitArg (d m : ℕ) : ℚ := tau*m/size d

theorem twist_error {d m : ℕ} (hm : m < size d) :
    |(unitArg d m:ℝ) - angle d m| ≤ (tauErr:ℝ) := by
  have h : (0:ℝ) < size d := by exact_mod_cast size_pos d
  have l : (m:ℝ) ≤ size d := by exact_mod_cast hm.le
  unfold angle unitArg
  rw [Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_natCast,
    ← sub_div,← sub_mul,abs_div,abs_mul,abs_of_pos h,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  exact (div_le_iff₀ h).mpr (mul_le_mul tau_error l (Nat.cast_nonneg m)
    ((abs_nonneg _).trans tau_error))

def rotation (d m : ℕ) : Disk := (rot (unitArg d m)).widen tauErr

theorem rotation_ok {d m : ℕ} (hm : m < size d) : (rotation d m).Covers (root d m) :=
  (rot_ok _).widen ((norm_expI_sub_expI_le _ _).trans (twist_error hm))

inductive Tree
  | empty
  | leaf (a : FixedDisk)
  | fork (even odd : Tree)

namespace Tree

def merge : Tree → Tree → Tree
  | .empty, b => b
  | a, .empty => a
  | .leaf a, .leaf b => .leaf (a.add b)
  | .fork a b, .fork c e => .fork (merge a c) (merge b e)
  | _, _ => .leaf ⟨0,0,0,false⟩

def basis (a : Disk) : ℕ → ℕ → Tree
  | 0, _ => .leaf (FixedDisk.encode a)
  | d+1, k =>
    let t := basis a d (k/2)
    if k%2 = 0 then .fork t .empty else .fork .empty t

inductive Tracks (m : ℕ) : ℕ → Tree → ℂ → Prop
  | empty (d : ℕ) : Tracks m d .empty 0
  | leaf {a : FixedDisk} {z : ℂ} (ha : a.Covers z) : Tracks m 0 (.leaf a) z
  | fork {d : ℕ} {a b : Tree} {u v : ℂ}
      (ha : Tracks m d a u) (hb : Tracks m d b v) :
      Tracks m (d+1) (.fork a b) (u+v*root (d+1) m)

variable {d m : ℕ} {a b : Tree} {u v : ℂ}

theorem Tracks.merge (ha : Tracks m d a u) (hb : Tracks m d b v) :
    Tracks m d (a.merge b) (u+v) := by
  induction ha generalizing b v with
  | empty => simpa [Tree.merge]
  | leaf h =>
    cases hb with
    | empty => simpa [Tree.merge] using Tracks.leaf (m:=m) h
    | leaf h' => exact .leaf (h.add h')
  | fork h k ih ik =>
    cases hb with
    | empty => simpa [Tree.merge] using Tracks.fork h k
    | fork g f =>
      rw [Tree.merge,add_add_add_comm,← add_mul]
      exact .fork (ih g) (ik f)

theorem basis_ok {z : ℂ} {x : Disk} (h : x.Covers z) (d m k : ℕ) :
    Tracks m d (basis x d k) (z * root d m ^ k) := by
  induction d generalizing k with
  | zero =>
    have e : root 0 m = 1 := by simpa [root,angle,size] using period m
    rw [e,one_pow,mul_one]
    exact .leaf (FixedDisk.encode_ok h)
  | succ d ih =>
    have even : root d m ^ (k/2) = root (d+1) m ^ (2*(k/2)) := by
      rw [← root_sq,← sq,← pow_mul]
    rw [basis]
    split
    next hk =>
      have ht := Tracks.fork (ih (k/2)) (Tracks.empty d)
      rw [zero_mul,add_zero,even,show 2*(k/2) = k by omega] at ht
      exact ht
    next hk =>
      have ht := Tracks.fork (Tracks.empty d) (ih (k/2))
      rw [zero_add,even,mul_assoc,← pow_succ,show 2*(k/2)+1 = k by omega] at ht
      exact ht

def advance (w : FixedDisk) : Tree → Tree
  | .empty => .empty
  | .leaf a => .leaf (a.spin w)
  | .fork l r => .fork (advance w l) (advance w r)

theorem Tracks.advance {w : FixedDisk} {z : ℂ} (ha : Tracks m d a u)
    (hw : w.Covers z) (hz : ‖z‖ = 1) : Tracks m d (Tree.advance w a) (u*z) := by
  induction ha with
  | empty => rw [zero_mul];exact .empty _
  | leaf h => exact .leaf (h.spin hw hz)
  | fork _ _ l r =>
    rw [add_mul,mul_right_comm _ (root _ _) z]
    exact .fork l r

inductive Memo (α : Type) : ℕ → Type
  | constant (x : Thunk α) {d : ℕ} : Memo α d
  | split {d : ℕ} (even odd : Memo α d) : Memo α (d+1)

def memo {α : Type} : (d : ℕ) → (ℕ → α) → Memo α d
  | 0, f => .constant (Thunk.mk fun _ => f 0)
  | d+1, f =>
    .split (memo d (fun i => f (2*i))) (memo d (fun i => f (2*i+1)))

def Memo.get {α : Type} : {d : ℕ} → Memo α d → ℕ → α
  | _, .constant x, _ => x.get
  | _+1, .split e o, i =>
    if i%2 = 0 then e.get (i/2) else o.get (i/2)

theorem memo_eq {α : Type} (f : ℕ → α) {i d : ℕ} (h : i < size d) :
    (memo d f).get i = f i := by
  induction d generalizing f i with
  | zero =>
    have : i = 0 := Nat.eq_zero_of_le_zero (by simpa [size] using h)
    subst i
    rfl
  | succ d ih =>
    have h' : i/2 < size d := by
      rw [show size (d+1) = size d*2 from pow_succ _ _] at h
      omega
    rw [memo,Memo.get]
    change (if i%2 = 0 then (memo d (fun j => f (2*j))).get (i/2)
              else (memo d (fun j => f (2*j+1))).get (i/2)) = _
    split
    · rw [ih _ h'];exact congrArg f (by omega)
    · rw [ih _ h'];exact congrArg f (by omega)

abbrev Frame (d : ℕ) := Memo FixedDisk d

def transform : (d : ℕ) → Tree → (ℕ → FixedDisk) → Frame d
  | 0, .leaf a, _ => .constant (Thunk.mk fun _ => a)
  | d+1, .fork a b, w =>
    let r := fun i => w (2*i)
    let l := transform d a r
    let u := transform d b r
    memo (d+1) fun i =>
      let j := i % size d
      (l.get j).add ((u.get j).spin (w i))
  | _, .empty, _ => .constant (Thunk.mk fun _ => FixedDisk.nil)
  | _, _, _ => .constant (Thunk.mk fun _ => ⟨0,0,0,false⟩)

def pixel {d : ℕ} (v : Frame d) (m : ℕ) : FixedDisk := v.get (m % size d)

def lookup {d : ℕ} (v : Frame d) (m : ℕ) : Disk := (pixel v m).decode

theorem Tracks.read (ha : Tracks m d a u) {w : ℕ → FixedDisk}
    (hw : ∀ i < size d, (w i).Covers (root d i)) :
    (pixel (transform d a w) m).Covers u := by
  induction ha generalizing w with
  | empty d =>
    cases d <;> exact FixedDisk.nil_ok
  | leaf h => exact h
  | @fork d a b u v l r ih ik =>
    have stepOK : ∀ i < size d, (w (2*i)).Covers (root d i) := by
      intro i hi
      rw [← root_double]
      apply hw
      rw [show size (d+1) = size d*2 from pow_succ _ _]
      omega
    have hm := hw (m % size (d+1)) (Nat.mod_lt _ (size_pos _))
    rw [root_mod] at hm
    have eq : m % size (d+1) % size d = m % size d :=
      Nat.mod_mod_of_dvd _ (by unfold size; rw [pow_succ];exact dvd_mul_right _ _)
    simp only [pixel,transform,memo_eq _ (Nat.mod_lt m (size_pos (d+1))),eq]
    exact (ih stepOK).add ((ik stepOK).spin hm (root_norm _ _))

def powers : (d : ℕ) → FixedDisk → Frame d
  | 0, _ => .constant (Thunk.mk fun _ => FixedDisk.one)
  | d+1, w =>
    let a := powers d (w.spin w)
    memo (d+1) fun i => if i%2 = 0 then a.get (i/2) else (a.get (i/2)).spin w

theorem powers_ok {x : ℂ} {w : FixedDisk} (h : w.Covers x) (hx : ‖x‖ = 1) (d i : ℕ)
    (hi : i < size d) : ((powers d w).get i).Covers (x^i) := by
  induction d generalizing x w i with
  | zero =>
    have : i = 0 := Nat.eq_zero_of_le_zero (by simpa [size] using hi)
    subst i
    rw [pow_zero]
    exact FixedDisk.one_ok
  | succ d ih =>
    have h' := ih (h.spin h hx) (by rw [norm_mul,hx,one_mul]) (i/2)
      (by rw [show size (d+1) = size d*2 from pow_succ _ _] at hi;omega)
    rw [← sq,← pow_mul] at h'
    simp only [powers,memo_eq _ hi]
    split
    next ht =>
      change i%2 = 0 at ht
      rwa [show 2*(i/2) = i by omega] at h'
    next ht =>
      change ¬i%2 = 0 at ht
      have h'' := h'.spin h hx
      rwa [← pow_succ x (2*(i/2)),show 2*(i/2)+1 = i by omega] at h''

theorem root_pow (d m : ℕ) : root d m = root d 1 ^ m := by
  unfold root expI angle
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

def roots (d : ℕ) : Frame d :=
  powers d (FixedDisk.encode (rotation d (1 % size d)))

def fft (d : ℕ) (a : Tree) : Frame d :=
  let w := roots d
  transform d a (pixel w)

theorem Tracks.fft (ha : Tracks m d a u) : (lookup (Tree.fft d a) m).Covers u := by
  unfold lookup
  apply ha.read
  intro i hi
  have h := rotation_ok (Nat.mod_lt 1 (size_pos d))
  rw [root_mod] at h
  simp only [pixel,roots,Nat.mod_eq_of_lt hi]
  rw [root_pow]
  exact powers_ok (FixedDisk.encode_ok h) (root_norm _ _) _ _ hi

end Tree
end Psi094.Final.Eval.Fourier
