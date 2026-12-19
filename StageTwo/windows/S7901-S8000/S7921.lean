import Direct300.Schedule

namespace Direct300.S7921

def slice : Slice := ⟨27339620685, 27342917152, 92218897578, 92230541526, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206030 := by decide +kernel

def plan : Schedule 27339620685 27342917152 92218897578 92230541526 :=
  .leaf slice bounds.1

end Direct300.S7921
