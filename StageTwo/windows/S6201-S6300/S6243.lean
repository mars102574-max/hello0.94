import Direct300.Schedule

namespace Direct300.S6243

def slice : Slice := ⟨21780743612, 21784074189, 72680350475, 72691994424, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208162 := by decide +kernel

def plan : Schedule 21780743612 21784074189 72680350475 72691994424 :=
  .leaf slice bounds.1

end Direct300.S6243
