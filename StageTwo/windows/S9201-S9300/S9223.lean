import Direct300.Schedule

namespace Direct300.S9223

def slice : Slice := ⟨31617284427, 31620559445, 107379319704, 107390963655, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204689 := by decide +kernel

def plan : Schedule 31617284427 31620559445 107379319704 107390963655 :=
  .leaf slice bounds.1

end Direct300.S9223
