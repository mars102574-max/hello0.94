import Direct300.Schedule

namespace Direct300.S9162

def slice : Slice := ⟨31417479568, 31420755515, 106669038790, 106680682737, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204747 := by decide +kernel

def plan : Schedule 31417479568 31420755515 106669038790 106680682737 :=
  .leaf slice bounds.1

end Direct300.S9162
