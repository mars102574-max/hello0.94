import Direct300.Schedule

namespace Direct300.S8720

def slice : Slice := ⟨29967986708, 29971269598, 101522413153, 101534057101, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205181 := by decide +kernel

def plan : Schedule 29967986708 29971269598 101522413153 101534057101 :=
  .leaf slice bounds.1

end Direct300.S8720
