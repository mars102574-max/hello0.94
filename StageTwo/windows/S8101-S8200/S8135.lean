import Direct300.Schedule

namespace Direct300.S8135

def slice : Slice := ⟨28044660485, 28047953175, 94710702751, 94722346699, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205794 := by decide +kernel

def plan : Schedule 28044660485 28047953175 94710702751 94722346699 :=
  .leaf slice bounds.1

end Direct300.S8135
