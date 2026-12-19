import Direct300.Schedule

namespace Direct300.S0604

def slice : Slice := ⟨2354732530, 2358434465, 7023820157, 7035452129, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 231371 := by decide +kernel

def plan : Schedule 2354732530 2358434465 7023820157 7035452129 :=
  .leaf slice bounds.1

end Direct300.S0604
