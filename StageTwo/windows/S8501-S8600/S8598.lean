import Direct300.Schedule

namespace Direct300.S8598

def slice : Slice := ⟨29567352403, 29570637277, 100101851325, 100113495274, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205305 := by decide +kernel

def plan : Schedule 29567352403 29570637277 100101851325 100113495274 :=
  .leaf slice bounds.1

end Direct300.S8598
