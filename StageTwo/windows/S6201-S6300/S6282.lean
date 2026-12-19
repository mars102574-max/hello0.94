import Direct300.Schedule

namespace Direct300.S6282

def slice : Slice := ⟨21910618975, 21913948651, 73134464500, 73146108449, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208105 := by decide +kernel

def plan : Schedule 21910618975 21913948651 73134464500 73146108449 :=
  .leaf slice bounds.1

end Direct300.S6282
