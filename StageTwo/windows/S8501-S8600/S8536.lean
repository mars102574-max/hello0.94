import Direct300.Schedule

namespace Direct300.S8536

def slice : Slice := ⟨29363658131, 29366944025, 99379926460, 99391570411, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205369 := by decide +kernel

def plan : Schedule 29363658131 29366944025 99379926460 99391570411 :=
  .leaf slice bounds.1

end Direct300.S8536
