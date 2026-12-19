import Direct300.Schedule

namespace Direct300.S0357

def slice : Slice := ⟨1429178124, 1432985249, 4149450311, 4161110579, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 237946 := by decide +kernel

def plan : Schedule 1429178124 1432985249 4149450311 4161110579 :=
  .leaf slice bounds.1

end Direct300.S0357
