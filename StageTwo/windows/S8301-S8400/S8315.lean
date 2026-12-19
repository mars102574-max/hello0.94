import Direct300.Schedule

namespace Direct300.S8315

def slice : Slice := ⟨28637066643, 28640356239, 96806613643, 96818257594, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205600 := by decide +kernel

def plan : Schedule 28637066643 28640356239 96806613643 96818257594 :=
  .leaf slice bounds.1

end Direct300.S8315
