import Direct300.Schedule

namespace Direct300.S5773

def slice : Slice := ⟨20212733560, 20216075503, 67207694254, 67219338204, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208872 := by decide +kernel

def plan : Schedule 20212733560 20216075503 67207694254 67219338204 :=
  .leaf slice bounds.1

end Direct300.S5773
