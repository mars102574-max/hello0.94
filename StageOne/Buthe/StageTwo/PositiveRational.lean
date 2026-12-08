import Init

namespace Buthe.StageTwo

/-- Nonnegative rational used by the analytic enclosure code. Keeping the
    numerator and positive denominator unreduced makes comparison a pure
    integer decision and never needs a normalization oracle. -/
structure PosRat where
  num : Nat
  den : Nat
  positive : 0 < den

namespace PosRat

def Le (a b : PosRat) : Prop := a.num * b.den ≤ b.num * a.den
instance : LE PosRat := ⟨Le⟩

instance (a b : PosRat) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num*b.den ≤ b.num*a.den))

def zero : PosRat := ⟨0,1,by decide⟩
def one : PosRat := ⟨1,1,by decide⟩

theorem le_refl (a : PosRat) : a ≤ a := Nat.le_refl _

private theorem assocMul (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b c, Nat.mul_add, ih]

private theorem swapTail (a b c : Nat) : a*b*c = a*c*b := by
  rw [assocMul, Nat.mul_comm b c, ←assocMul]

theorem le_trans {a b c : PosRat} (ab : a ≤ b) (bc : b ≤ c) : a ≤ c := by
  apply Nat.le_of_mul_le_mul_right (c := b.den) _ b.positive
  have l := Nat.mul_le_mul_right c.den ab
  have r := Nat.mul_le_mul_right a.den bc
  calc
    a.num*c.den*b.den = a.num*b.den*c.den := swapTail ..
    _ ≤ b.num*a.den*c.den := l
    _ = b.num*c.den*a.den := swapTail ..
    _ ≤ c.num*b.den*a.den := r
    _ = c.num*a.den*b.den := swapTail ..

def mul (a b : PosRat) : PosRat :=
  ⟨a.num*b.num, a.den*b.den, Nat.mul_pos a.positive b.positive⟩

private theorem crossMul (a b c d : Nat) : a*b*(c*d) = a*c*(b*d) := by
  rw [←assocMul (a*b) c d, swapTail a b c, assocMul (a*c) b d]

theorem mul_mono {a b c d : PosRat} (ab : a ≤ b) (cd : c ≤ d) :
    a.mul c ≤ b.mul d := by
  change (a.num*c.num)*(b.den*d.den) ≤ (b.num*d.num)*(a.den*c.den)
  rw [crossMul a.num c.num b.den d.den, crossMul b.num d.num a.den c.den]
  exact Nat.mul_le_mul ab cd

def add (a b : PosRat) : PosRat :=
  ⟨a.num*b.den + b.num*a.den, a.den*b.den, Nat.mul_pos a.positive b.positive⟩

private theorem dist (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm (a+b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem add_mono {a b c d : PosRat} (ab : a ≤ b) (cd : c ≤ d) :
    a.add c ≤ b.add d := by
  change (a.num*c.den+c.num*a.den)*(b.den*d.den) ≤
    (b.num*d.den+d.num*b.den)*(a.den*c.den)
  rw [dist, dist]
  apply Nat.add_le_add
  · rw [crossMul a.num c.den b.den d.den, crossMul b.num d.den a.den c.den,
        Nat.mul_comm d.den c.den]
    exact Nat.mul_le_mul_right _ ab
  · rw [Nat.mul_comm b.den d.den, Nat.mul_comm a.den c.den,
        crossMul c.num a.den d.den b.den, crossMul d.num b.den c.den a.den,
        Nat.mul_comm b.den a.den]
    exact Nat.mul_le_mul_right _ cd

def Same (a b : PosRat) : Prop := a ≤ b ∧ b ≤ a

theorem same_refl (a : PosRat) : a.Same a := ⟨le_refl a, le_refl a⟩
theorem same_symm {a b : PosRat} (h : a.Same b) : b.Same a := ⟨h.2,h.1⟩
theorem same_trans {a b c : PosRat} (ab : a.Same b) (bc : b.Same c) : a.Same c :=
  ⟨le_trans ab.1 bc.1, le_trans bc.2 ab.2⟩

theorem add_congr {a b c d : PosRat} (ab : a.Same b) (cd : c.Same d) :
    (a.add c).Same (b.add d) := ⟨add_mono ab.1 cd.1, add_mono ab.2 cd.2⟩

theorem mul_congr {a b c d : PosRat} (ab : a.Same b) (cd : c.Same d) :
    (a.mul c).Same (b.mul d) := ⟨mul_mono ab.1 cd.1, mul_mono ab.2 cd.2⟩

theorem one_mul (x : PosRat) : (one.mul x).Same x := by
  constructor
  · change (1*x.num)*x.den ≤ x.num*(1*x.den)
    rw [Nat.one_mul, Nat.one_mul]
    exact Nat.le_refl _
  · change x.num*(1*x.den) ≤ (1*x.num)*x.den
    rw [Nat.one_mul, Nat.one_mul]
    exact Nat.le_refl _

theorem mul_assoc (x y z : PosRat) : ((x.mul y).mul z).Same (x.mul (y.mul z)) := by
  have eq : (x.num*y.num*z.num)*(x.den*(y.den*z.den)) =
      (x.num*(y.num*z.num))*(x.den*y.den*z.den) := by rw [assocMul x.num y.num z.num, assocMul x.den y.den z.den]
  exact ⟨Nat.le_of_eq eq,Nat.le_of_eq eq.symm⟩

theorem add_zero (x : PosRat) : (x.add zero).Same x := by
  have eq : (x.num*1+0*x.den)*x.den=x.num*(x.den*1) := by
    rw [Nat.mul_one, Nat.zero_mul, Nat.add_zero, Nat.mul_one]
  exact ⟨Nat.le_of_eq eq,Nat.le_of_eq eq.symm⟩

theorem mul_zero (x : PosRat) : (x.mul zero).Same zero := by
  have eq : (x.num*0)*1=0*(x.den*1) := by rw [Nat.mul_zero, Nat.zero_mul, Nat.zero_mul]
  exact ⟨Nat.le_of_eq eq,Nat.le_of_eq eq.symm⟩

theorem weighted_add_mono (a u v s : PosRat) (h : u.add v ≤ s) :
    (a.mul u).add (a.mul v) ≤ a.mul s := by
  have term (x y d : Nat) : (a.num*x)*(a.den*y)*(a.den*d) =
      (a.num*(a.den*a.den))*(x*y*d) := by
    rw [crossMul a.num x a.den y, crossMul (a.num*a.den) (x*y) a.den d,
        assocMul a.num a.den a.den]
  have left : (((a.num*u.num)*(a.den*v.den) + (a.num*v.num)*(a.den*u.den))*(a.den*s.den)) =
      (a.num*(a.den*a.den))*((u.num*v.den+v.num*u.den)*s.den) := by
    rw [dist, term, term, dist (u.num*v.den) (v.num*u.den) s.den, Nat.mul_add]
  have right : (a.num*s.num)*((a.den*u.den)*(a.den*v.den)) =
      (a.num*(a.den*a.den))*(s.num*(u.den*v.den)) := by
    rw [crossMul a.den u.den a.den v.den, crossMul]
  change ((a.num*u.num)*(a.den*v.den) + (a.num*v.num)*(a.den*u.den))*(a.den*s.den) ≤
    (a.num*s.num)*((a.den*u.den)*(a.den*v.den))
  rw [left, right]
  exact Nat.mul_le_mul_left (a.num*(a.den*a.den)) h

def pow (a : PosRat) (n : Nat) : PosRat :=
  ⟨a.num^n, a.den^n, Nat.pow_pos a.positive⟩

private theorem powProduct (a b n : Nat) : (a*b)^n = a^n*b^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, ih, crossMul, ←Nat.pow_succ, ←Nat.pow_succ]

theorem pow_mono {a b : PosRat} (ab : a ≤ b) (n : Nat) : a.pow n ≤ b.pow n := by
  change a.num^n*b.den^n ≤ b.num^n*a.den^n
  rw [←powProduct, ←powProduct]
  exact Nat.pow_le_pow_left ab n

theorem pow_succ (a : PosRat) (n : Nat) : (a.pow (n+1)).Same ((a.pow n).mul a) := by
  have eq : a.num^(n+1)*(a.den^n*a.den) = (a.num^n*a.num)*a.den^(n+1) := by
    rw [Nat.pow_succ, Nat.pow_succ]
  exact ⟨Nat.le_of_eq eq, Nat.le_of_eq eq.symm⟩

def inv (a : PosRat) (strict : 0 < a.num) : PosRat :=
  ⟨a.den, a.num, strict⟩

theorem inv_antitone {a b : PosRat} (ap : 0 < a.num) (bp : 0 < b.num)
    (ab : a ≤ b) : b.inv bp ≤ a.inv ap := by
  change b.den * a.num ≤ a.den * b.num
  rw [Nat.mul_comm b.den, Nat.mul_comm a.den]
  exact ab

/-- Coefficientwise monotonicity of Horner evaluation on a positive argument.
    This is the enclosure step for the positive majorant of a signed series. -/
def horner (x : PosRat) : List PosRat → PosRat
  | [] => zero
  | c :: cs => c.add (x.mul (horner x cs))

inductive CoeffLe : List PosRat → List PosRat → Prop where
  | nil : CoeffLe [] []
  | cons {a b : PosRat} {as bs} : a ≤ b → CoeffLe as bs → CoeffLe (a::as) (b::bs)

theorem horner_mono {x y : PosRat} {as bs : List PosRat} (xy : x ≤ y) (coeff : CoeffLe as bs) :
    horner x as ≤ horner y bs := by
  induction coeff with
  | nil => exact le_refl _
  | cons h _ ih => exact add_mono h (mul_mono xy ih)

end PosRat
end Buthe.StageTwo
