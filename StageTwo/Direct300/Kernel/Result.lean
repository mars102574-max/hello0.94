import Direct300.Certification

namespace Direct300
open Psi094.Shard
set_option autoImplicit false

/-- Store the rows together with their proof at every internal node of the schedule. -/
structure Solved {a b l r : ℕ} (p : Schedule a b l r) where
  rows : Psi094.Shard.Data
  certificate : Certified p rows

def Solved.join {a b c l m r : ℕ} {p : Schedule a b l m} {q : Schedule b c m r}
    (x : Solved p) (y : Solved q) : Solved (.join p q) :=
  ⟨x.rows ++ y.rows, x.certificate.join y.certificate⟩

end Direct300
