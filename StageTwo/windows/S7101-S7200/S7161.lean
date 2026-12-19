import Direct300.Schedule

namespace Direct300.S7161

def slice : Slice := ⟨24828937581, 24832248418, 83369496026, 83381139979, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206928 := by decide +kernel

def plan : Schedule 24828937581 24832248418 83369496026 83381139979 :=
  .leaf slice bounds.1

end Direct300.S7161
