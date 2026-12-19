import Direct300.Schedule

namespace Direct300.S4010

def slice : Slice := ⟨14276338489, 14279734673, 46679028783, 46690673794, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212262 := by decide +kernel

def plan : Schedule 14276338489 14279734673 46679028783 46690673794 :=
  .leaf slice bounds.1

end Direct300.S4010
