import Direct300.Schedule

namespace Direct300.S2204

def slice : Slice := ⟨8068357039, 8071845610, 25648141757, 25659786763, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 218036 := by decide +kernel

def plan : Schedule 8068357039 8071845610 25648141757 25659786763 :=
  .leaf slice bounds.1

end Direct300.S2204
