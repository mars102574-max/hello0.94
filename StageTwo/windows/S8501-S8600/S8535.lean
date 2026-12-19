import Direct300.Schedule

namespace Direct300.S8535

def slice : Slice := ⟨29360372221, 29363658131, 99368282512, 99379926460, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205370 := by decide +kernel

def plan : Schedule 29360372221 29363658131 99368282512 99379926460 :=
  .leaf slice bounds.1

end Direct300.S8535
