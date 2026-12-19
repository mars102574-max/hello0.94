import Direct300.Schedule

namespace Direct300.S9201

def slice : Slice := ⟨31545230194, 31548505546, 107123152816, 107134796765, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204710 := by decide +kernel

def plan : Schedule 31545230194 31548505546 107123152816 107134796765 :=
  .leaf slice bounds.1

end Direct300.S9201
