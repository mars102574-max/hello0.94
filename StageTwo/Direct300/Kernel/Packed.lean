import Direct300.Kernel.Limits
import Direct300.Pages

namespace Direct300.Kernel
open Psi094.Shard
set_option autoImplicit false

namespace Packed

/-- One digit stores the Q80 offset, the sign at the left endpoint and two method flags. -/
def radix (a b : ℕ) : ℕ := 8 * ((b-a)*unit+1)

def digit (a : ℕ) (p : Bracket) : ℕ :=
  8*(p.left.x-a*unit) + 4*p.left.neg.toNat + 2*p.left.euler.toNat + p.right.euler.toNat

def encode (a b : ℕ) (ps : List Bracket) : ℕ :=
  ps.foldr (fun p z => digit a p + radix a b*z) 0

def read (a d : ℕ) : Bracket :=
  let x := a*unit + d/8
  let neg := d/4%2 == 1
  ⟨⟨x,neg,d/2%2 == 1⟩,⟨x+1,!neg,d%2 == 1⟩⟩

def decode (a b : ℕ) : ℕ → ℕ → List Bracket
  | 0, _ => []
  | n+1, z => read a (z % radix a b) :: decode a b n (z / radix a b)

theorem size (a b n z : ℕ) :
    (data (decode a b n z)).length = n ∧ span (data (decode a b n z)) = n := by
  induction n generalizing z with
  | zero => simp [decode,data,span]
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih (z / radix a b)
    rw [decode,show ∀ p ps, data (p::ps) = p.row :: data ps from fun _ _ => rfl]
    refine ⟨by rw [List.length_cons,h₁],?_⟩
    rw [show ∀ x xs, span (x::xs) = x.2-x.1 + span xs from fun x xs => by
      simp [span],h₂]
    simp [Bracket.row,read,Nat.add_comm]

def check (a b n z : ℕ) : Bool :=
  z < radix a b ^ n && validRows a b (decode a b n z)

theorem sheet {a b n z : ℕ} (ok : check a b n z = true) :
    Fine.Sheet a b n n (data (decode a b n z)) := by
  have s := rows_sound (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨hn,hw⟩ := size a b n z
  rw [hn,hw] at s
  exact s

def checked (a b n z : ℕ) (ok : check a b n z = true) : Pack a b :=
  ⟨data (decode a b n z),n,n,sheet ok⟩

end Packed

structure Segment (a b : ℕ) where
  pack : Pack a b
  pages : Direct300.Pages pack.rows

def Segment.leaf {a b : ℕ} (p : Pack a b) : Segment a b := ⟨p,.leaf p.rows⟩

def Segment.join {a b c : ℕ} (x : Segment a b) (y : Segment b c) : Segment a c :=
  ⟨x.pack.join y.pack,.join x.pages y.pages⟩

end Direct300.Kernel
