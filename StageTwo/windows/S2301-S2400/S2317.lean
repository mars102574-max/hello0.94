import Direct300.Schedule

namespace Direct300.S2317

def slice : Slice := ⟨8462118867, 8465599533, 26964027821, 26975672830, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217542 := by decide +kernel

def plan : Schedule 8462118867 8465599533 26964027821 26975672830 :=
  .leaf slice bounds.1

end Direct300.S2317
