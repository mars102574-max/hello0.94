import Direct300.Schedule

namespace Direct300.S0375

def slice : Slice := ⟨1497627248, 1501425152, 4359335107, 4370995372, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 237369 := by decide +kernel

def plan : Schedule 1497627248 1501425152 4359335107 4370995372 :=
  .leaf slice bounds.1

end Direct300.S0375
