import Direct300.Schedule

namespace Direct300.S8528

def slice : Slice := ⟨29337370386, 29340656412, 99286774867, 99298418816, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205377 := by decide +kernel

def plan : Schedule 29337370386 29340656412 99286774867 99298418816 :=
  .leaf slice bounds.1

end Direct300.S8528
