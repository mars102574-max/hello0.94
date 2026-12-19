import Direct300.Schedule

namespace Direct300.S8526

def slice : Slice := ⟨29330798284, 29334084343, 99263486967, 99275130916, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205379 := by decide +kernel

def plan : Schedule 29330798284 29334084343 99263486967 99275130916 :=
  .leaf slice bounds.1

end Direct300.S8526
