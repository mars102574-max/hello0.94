import Direct300.Schedule

namespace Direct300.S5022

def slice : Slice := ⟨17695447444, 17698809814, 58463088248, 58474732201, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 210149 := by decide +kernel

def plan : Schedule 17695447444 17698809814 58463088248 58474732201 :=
  .leaf slice bounds.1

end Direct300.S5022
