import Direct300.Schedule

namespace Direct300.S2885

def slice : Slice := ⟨10429038342, 10432484750, 33578393176, 33590038185, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215401 := by decide +kernel

def plan : Schedule 10429038342 10432484750 33578393176 33590038185 :=
  .leaf slice bounds.1

end Direct300.S2885
