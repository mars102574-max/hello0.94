import Direct300.Schedule

namespace Direct300.S6930

def slice : Slice := ⟨24063592692, 24066908225, 80679743717, 80691387664, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207221 := by decide +kernel

def plan : Schedule 24063592692 24066908225 80679743717 80691387664 :=
  .leaf slice bounds.1

end Direct300.S6930
