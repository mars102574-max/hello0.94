import Direct300.Schedule

namespace Direct300.S7656

def slice : Slice := ⟨26465417877, 26468719178, 89133250984, 89144894933, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206332 := by decide +kernel

def plan : Schedule 26465417877 26468719178 89133250984 89144894933 :=
  .leaf slice bounds.1

end Direct300.S7656
