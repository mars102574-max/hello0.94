"""High-precision page data. No floating-point literal enters Lean."""
from hp import need,atomic
def paper(tag,lo,hi,offset,xs):
    # Exact center m/2^101, endpoints (2m +/- 1)/2^102.
    return f"""import Init
namespace Batch9400.{tag}
set_option maxRecDepth 65536
set_option maxHeartbeats 1500000
def centers : List Nat := [{','.join(map(str,xs))}]
def bounds (m : Nat) : Nat × Nat := (2*m-1,2*m+1)
def narrow := centers.map bounds
def geometry : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | p, (a,b)::xs => Nat.blt p a && Nat.beq (a+2) b && Nat.ble b ({hi}*2^102) && geometry b xs
theorem checked : geometry ({lo}*2^102) narrow = true ∧
    narrow.length = {len(xs)} ∧ {offset} + narrow.length = {offset+len(xs)} := by decide +kernel
def contained : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | (a,b)::xs, (c,d)::ys =>
    Nat.ble (c*2^82) a && Nat.ble b (d*2^82) && contained xs ys
  | _, _ => false
#print axioms checked
end Batch9400.{tag}
"""
def place(src,tag,info,xs):
    p=src/'Batch9400'/tag/'Paper.lean'
    atomic(p,paper(tag,info['lo'],info['hi'],info['prefix_lo'],xs).encode())
    return 'Batch9400.'+tag+'.Paper'
