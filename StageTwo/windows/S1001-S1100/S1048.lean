import Direct300.Schedule

namespace Direct300.S1048

def slice : Slice := ⟨3975101119, 3978707465, 12188414668, 12200046638, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 225397 := by decide +kernel

def plan : Schedule 3975101119 3978707465 12188414668 12200046638 :=
  .leaf slice bounds.1

end Direct300.S1048
