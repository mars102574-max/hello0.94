import Direct300.Schedule

namespace Direct300.S7002

def slice : Slice := ⟨24302258411, 24305572462, 81518108075, 81529752022, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207129 := by decide +kernel

def plan : Schedule 24302258411 24305572462 81518108075 81529752022 :=
  .leaf slice bounds.1

end Direct300.S7002
