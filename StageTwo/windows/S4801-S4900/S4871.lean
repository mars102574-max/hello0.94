import Direct300.Schedule

namespace Direct300.S4871

def slice : Slice := ⟨17187389007, 17190755883, 56704851891, 56716495838, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210430 := by decide +kernel

def plan : Schedule 17187389007 17190755883 56704851891 56716495838 :=
  .leaf slice bounds.1

end Direct300.S4871
