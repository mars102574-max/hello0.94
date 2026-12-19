import Direct300.Schedule

namespace Direct300.S7490

def slice : Slice := ⟨25917142291, 25920446713, 87200355385, 87211999332, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206527 := by decide +kernel

def plan : Schedule 25917142291 25920446713 87200355385 87211999332 :=
  .leaf slice bounds.1

end Direct300.S7490
