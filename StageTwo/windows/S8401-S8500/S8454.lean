import Direct300.Schedule

namespace Direct300.S8454

def slice : Slice := ⟨29094158443, 29097445698, 98425122611, 98436766560, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205454 := by decide +kernel

def plan : Schedule 29094158443 29097445698 98425122611 98436766560 :=
  .leaf slice bounds.1

end Direct300.S8454
