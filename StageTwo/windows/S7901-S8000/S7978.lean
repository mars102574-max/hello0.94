import Direct300.Schedule

namespace Direct300.S7978

def slice : Slice := ⟨27527490818, 27530786269, 92882602693, 92894246643, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205966 := by decide +kernel

def plan : Schedule 27527490818 27530786269 92882602693 92894246643 :=
  .leaf slice bounds.1

end Direct300.S7978
