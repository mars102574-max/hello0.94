import Direct300.Schedule

namespace Direct300.S8766

def slice : Slice := ⟨30118982991, 30122265141, 102058034824, 102069678773, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205135 := by decide +kernel

def plan : Schedule 30118982991 30122265141 102058034824 102069678773 :=
  .leaf slice bounds.1

end Direct300.S8766
