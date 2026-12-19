import Direct300.Schedule

namespace Direct300.S7446

def slice : Slice := ⟨25771728827, 25775034090, 86688021609, 86699665560, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206579 := by decide +kernel

def plan : Schedule 25771728827 25775034090 86688021609 86699665560 :=
  .leaf slice bounds.1

end Direct300.S7446
