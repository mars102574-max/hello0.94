import Direct300.Schedule

namespace Direct300.S0070

def slice : Slice := ⟨303163414, 307229804, 805383704, 816837979, 11454275⟩

theorem bounds : slice.Valid ∧ slice.pages = 254150 := by decide +kernel

def plan : Schedule 303163414 307229804 805383704 816837979 :=
  .leaf slice bounds.1

end Direct300.S0070
