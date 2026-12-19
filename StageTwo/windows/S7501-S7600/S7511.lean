import Direct300.Schedule

namespace Direct300.S7511

def slice : Slice := ⟨25986531169, 25989835192, 87444878321, 87456522270, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206502 := by decide +kernel

def plan : Schedule 25986531169 25989835192 87444878321 87456522270 :=
  .leaf slice bounds.1

end Direct300.S7511
