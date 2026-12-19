import Direct300.Schedule

namespace Direct300.S9394

def slice : Slice := ⟨32177093186, 32180365633, 109370435053, 109382079002, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204528 := by decide +kernel

def plan : Schedule 32177093186 32180365633 109370435053 109382079002 :=
  .leaf slice bounds.1

end Direct300.S9394
