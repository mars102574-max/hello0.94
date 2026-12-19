import Direct300.Schedule

namespace Direct300.S0232

def slice : Slice := ⟨948482624, 952372477, 2691917028, 2703577293, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 243116 := by decide +kernel

def plan : Schedule 948482624 952372477 2691917028 2703577293 :=
  .leaf slice bounds.1

end Direct300.S0232
