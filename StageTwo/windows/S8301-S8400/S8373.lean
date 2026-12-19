import Direct300.Schedule

namespace Direct300.S8373

def slice : Slice := ⟨28827835169, 28831123783, 97481962708, 97493606657, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205539 := by decide +kernel

def plan : Schedule 28827835169 28831123783 97481962708 97493606657 :=
  .leaf slice bounds.1

end Direct300.S8373
