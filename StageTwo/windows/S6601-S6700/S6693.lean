import Direct300.Schedule

namespace Direct300.S6693

def slice : Slice := ⟨23277219985, 23280540518, 77920127707, 77931771656, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207534 := by decide +kernel

def plan : Schedule 23277219985 23280540518 77920127707 77931771656 :=
  .leaf slice bounds.1

end Direct300.S6693
