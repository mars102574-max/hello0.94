import Direct300.Schedule

namespace Direct300.S4999

def slice : Slice := ⟨17618104833, 17621467879, 58195277414, 58206921362, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210191 := by decide +kernel

def plan : Schedule 17618104833 17621467879 58195277414 58206921362 :=
  .leaf slice bounds.1

end Direct300.S4999
