import Direct300.Schedule

namespace Direct300.S8012

def slice : Slice := ⟨27639526185, 27642821033, 93278496974, 93290140923, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205928 := by decide +kernel

def plan : Schedule 27639526185 27642821033 93278496974 93290140923 :=
  .leaf slice bounds.1

end Direct300.S8012
