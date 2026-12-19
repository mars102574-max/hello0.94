import Direct300.Schedule

namespace Direct300.S7043

def slice : Slice := ⟨24438117779, 24441430994, 81995509999, 82007153948, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207076 := by decide +kernel

def plan : Schedule 24438117779 24441430994 81995509999 82007153948 :=
  .leaf slice bounds.1

end Direct300.S7043
