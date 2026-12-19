import Direct300.Schedule

namespace Direct300.S8101

def slice : Slice := ⟨27932698652, 27935991935, 94314808471, 94326452420, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205831 := by decide +kernel

def plan : Schedule 27932698652 27935991935 94314808471 94326452420 :=
  .leaf slice bounds.1

end Direct300.S8101
