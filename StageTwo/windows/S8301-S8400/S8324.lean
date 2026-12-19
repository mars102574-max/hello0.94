import Direct300.Schedule

namespace Direct300.S8324

def slice : Slice := ⟨28666672392, 28669961834, 96911409189, 96923053137, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205591 := by decide +kernel

def plan : Schedule 28666672392 28669961834 96911409189 96923053137 :=
  .leaf slice bounds.1

end Direct300.S8324
