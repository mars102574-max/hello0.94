import Direct300.Schedule

namespace Direct300.S8510

def slice : Slice := ⟨29278219089, 29281505413, 99077183778, 99088827728, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205396 := by decide +kernel

def plan : Schedule 29278219089 29281505413 99077183778 99088827728 :=
  .leaf slice bounds.1

end Direct300.S8510
