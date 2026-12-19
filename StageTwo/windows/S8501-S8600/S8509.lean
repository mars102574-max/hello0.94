import Direct300.Schedule

namespace Direct300.S8509

def slice : Slice := ⟨29274932748, 29278219089, 99065539827, 99077183778, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205397 := by decide +kernel

def plan : Schedule 29274932748 29278219089 99065539827 99077183778 :=
  .leaf slice bounds.1

end Direct300.S8509
