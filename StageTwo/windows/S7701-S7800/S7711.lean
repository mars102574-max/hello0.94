import Direct300.Schedule

namespace Direct300.S7711

def slice : Slice := ⟨26646961917, 26650262200, 89773668201, 89785312150, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206268 := by decide +kernel

def plan : Schedule 26646961917 26650262200 89773668201 89785312150 :=
  .leaf slice bounds.1

end Direct300.S7711
