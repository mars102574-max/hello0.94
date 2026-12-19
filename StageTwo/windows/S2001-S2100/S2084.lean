import Direct300.Schedule

namespace Direct300.S2084

def slice : Slice := ⟨7649195741, 7652693207, 24250740623, 24262385633, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218592 := by decide +kernel

def plan : Schedule 7649195741 7652693207 24250740623 24262385633 :=
  .leaf slice bounds.1

end Direct300.S2084
