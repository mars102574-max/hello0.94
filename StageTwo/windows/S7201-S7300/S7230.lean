import Direct300.Schedule

namespace Direct300.S7230

def slice : Slice := ⟨25057338585, 25060648050, 84172928538, 84184572487, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206842 := by decide +kernel

def plan : Schedule 25057338585 25060648050 84172928538 84184572487 :=
  .leaf slice bounds.1

end Direct300.S7230
