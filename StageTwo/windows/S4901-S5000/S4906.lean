import Direct300.Schedule

namespace Direct300.S4906

def slice : Slice := ⟨17305211675, 17308577493, 57112390121, 57124034068, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210364 := by decide +kernel

def plan : Schedule 17305211675 17308577493 57112390121 57124034068 :=
  .leaf slice bounds.1

end Direct300.S4906
