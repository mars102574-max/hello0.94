import Direct300.Schedule

namespace Direct300.S8601

def slice : Slice := ⟨29577206976, 29580491801, 100136783174, 100148427124, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205302 := by decide +kernel

def plan : Schedule 29577206976 29580491801 100136783174 100148427124 :=
  .leaf slice bounds.1

end Direct300.S8601
