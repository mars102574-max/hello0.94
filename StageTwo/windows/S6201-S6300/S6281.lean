import Direct300.Schedule

namespace Direct300.S6281

def slice : Slice := ⟨21907289276, 21910618975, 73122820551, 73134464500, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208107 := by decide +kernel

def plan : Schedule 21907289276 21910618975 73122820551 73134464500 :=
  .leaf slice bounds.1

end Direct300.S6281
