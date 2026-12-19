import Direct300.Schedule

namespace Direct300.S0770

def slice : Slice := ⟨2965572878, 2969232095, 8954727115, 8966359085, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 228702 := by decide +kernel

def plan : Schedule 2965572878 2969232095 8954727115 8966359085 :=
  .leaf slice bounds.1

end Direct300.S0770
