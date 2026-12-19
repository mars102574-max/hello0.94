import Direct300.Schedule

namespace Direct300.S1219

def slice : Slice := ⟨4589669160, 4593254129, 14177807470, 14189452476, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 224061 := by decide +kernel

def plan : Schedule 4589669160 4593254129 14177807470 14189452476 :=
  .leaf slice bounds.1

end Direct300.S1219
