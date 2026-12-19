import Direct300.Schedule

namespace Direct300.S8518

def slice : Slice := ⟨29304509216, 29307795408, 99170335372, 99181979324, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205387 := by decide +kernel

def plan : Schedule 29304509216 29307795408 99170335372 99181979324 :=
  .leaf slice bounds.1

end Direct300.S8518
