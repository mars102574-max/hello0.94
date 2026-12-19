import Direct300.Schedule

namespace Direct300.S5753

def slice : Slice := ⟨20145889396, 20149231845, 66974815265, 66986459215, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208904 := by decide +kernel

def plan : Schedule 20145889396 20149231845 66974815265 66986459215 :=
  .leaf slice bounds.1

end Direct300.S5753
