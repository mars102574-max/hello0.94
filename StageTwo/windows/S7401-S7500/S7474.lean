import Direct300.Schedule

namespace Direct300.S7474

def slice : Slice := ⟨25864268943, 25867573670, 87014052194, 87025696143, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206546 := by decide +kernel

def plan : Schedule 25864268943 25867573670 87014052194 87025696143 :=
  .leaf slice bounds.1

end Direct300.S7474
