import Direct300.Schedule

namespace Direct300.S8765

def slice : Slice := ⟨30115700825, 30118982991, 102046390876, 102058034824, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205136 := by decide +kernel

def plan : Schedule 30115700825 30118982991 102046390876 102058034824 :=
  .leaf slice bounds.1

end Direct300.S8765
