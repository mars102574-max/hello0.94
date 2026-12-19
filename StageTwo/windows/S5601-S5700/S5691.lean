import Direct300.Schedule

namespace Direct300.S5691

def slice : Slice := ⟨19938607914, 19941951942, 66252890404, 66264534351, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209002 := by decide +kernel

def plan : Schedule 19938607914 19941951942 66252890404 66264534351 :=
  .leaf slice bounds.1

end Direct300.S5691
