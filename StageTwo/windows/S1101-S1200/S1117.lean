import Direct300.Schedule

namespace Direct300.S1117

def slice : Slice := ⟨4223569123, 4227164717, 12991020573, 13002652543, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224725 := by decide +kernel

def plan : Schedule 4223569123 4227164717 12991020573 13002652543 :=
  .leaf slice bounds.1

end Direct300.S1117
