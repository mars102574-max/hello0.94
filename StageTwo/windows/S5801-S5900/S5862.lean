import Direct300.Schedule

namespace Direct300.S5862

def slice : Slice := ⟨20510068186, 20513407901, 68244005753, 68255649702, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208733 := by decide +kernel

def plan : Schedule 20510068186 20513407901 68244005753 68255649702 :=
  .leaf slice bounds.1

end Direct300.S5862
