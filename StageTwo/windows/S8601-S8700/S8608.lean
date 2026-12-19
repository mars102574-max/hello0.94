import Direct300.Schedule

namespace Direct300.S8608

def slice : Slice := ⟨29600200406, 29603485116, 100218290819, 100229934768, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205295 := by decide +kernel

def plan : Schedule 29600200406 29603485116 100218290819 100229934768 :=
  .leaf slice bounds.1

end Direct300.S8608
