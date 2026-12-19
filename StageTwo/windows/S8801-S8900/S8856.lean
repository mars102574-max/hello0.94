import Direct300.Schedule

namespace Direct300.S8856

def slice : Slice := ⟨30414312479, 30417593193, 103105990273, 103117634222, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205045 := by decide +kernel

def plan : Schedule 30414312479 30417593193 103105990273 103117634222 :=
  .leaf slice bounds.1

end Direct300.S8856
