import Direct300.Schedule

namespace Direct300.S7624

def slice : Slice := ⟨26359766415, 26363068312, 88760644603, 88772288552, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206369 := by decide +kernel

def plan : Schedule 26359766415 26363068312 88760644603 88772288552 :=
  .leaf slice bounds.1

end Direct300.S7624
