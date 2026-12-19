import Direct300.Schedule

namespace Direct300.S8521

def slice : Slice := ⟨29314367741, 29317653883, 99205267222, 99216911172, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205384 := by decide +kernel

def plan : Schedule 29314367741 29317653883 99205267222 99216911172 :=
  .leaf slice bounds.1

end Direct300.S8521
