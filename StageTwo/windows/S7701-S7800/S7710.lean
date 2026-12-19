import Direct300.Schedule

namespace Direct300.S7710

def slice : Slice := ⟨26643661616, 26646961917, 89762024254, 89773668201, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206269 := by decide +kernel

def plan : Schedule 26643661616 26646961917 89762024254 89773668201 :=
  .leaf slice bounds.1

end Direct300.S7710
