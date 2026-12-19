import Direct300.Schedule

namespace Direct300.S8117

def slice : Slice := ⟨27985389084, 27988682088, 94501111659, 94512755610, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205813 := by decide +kernel

def plan : Schedule 27985389084 27988682088 94501111659 94512755610 :=
  .leaf slice bounds.1

end Direct300.S8117
