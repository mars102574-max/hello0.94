import Direct300.Schedule

namespace Direct300.S2739

def slice : Slice := ⟨9925276305, 9928730768, 31878221798, 31889866811, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 215904 := by decide +kernel

def plan : Schedule 9925276305 9928730768 31878221798 31889866811 :=
  .leaf slice bounds.1

end Direct300.S2739
