import Direct300.Schedule

namespace Direct300.S9116

def slice : Slice := ⟨31266769432, 31270046084, 106133417119, 106145061066, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204791 := by decide +kernel

def plan : Schedule 31266769432 31270046084 106133417119 106145061066 :=
  .leaf slice bounds.1

end Direct300.S9116
