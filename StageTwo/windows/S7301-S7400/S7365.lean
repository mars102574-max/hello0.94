import Direct300.Schedule

namespace Direct300.S7365

def slice : Slice := ⟨25503938731, 25507245554, 85744861706, 85756505656, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206677 := by decide +kernel

def plan : Schedule 25503938731 25507245554 85744861706 85756505656 :=
  .leaf slice bounds.1

end Direct300.S7365
