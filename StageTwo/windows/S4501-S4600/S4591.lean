import Direct300.Schedule

namespace Direct300.S4591

def slice : Slice := ⟨16243443966, 16246819616, 53444546057, 53456190004, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210979 := by decide +kernel

def plan : Schedule 16243443966 16246819616 53444546057 53456190004 :=
  .leaf slice bounds.1

end Direct300.S4591
