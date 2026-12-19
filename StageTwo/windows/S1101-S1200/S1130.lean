import Direct300.Schedule

namespace Direct300.S1130

def slice : Slice := ⟨4270300150, 4273893799, 13142236178, 13153868147, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224604 := by decide +kernel

def plan : Schedule 4270300150 4273893799 13142236178 13153868147 :=
  .leaf slice bounds.1

end Direct300.S1130
