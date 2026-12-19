import Direct300.Schedule

namespace Direct300.S7920

def slice : Slice := ⟨27336324200, 27339620685, 92207253630, 92218897578, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206031 := by decide +kernel

def plan : Schedule 27336324200 27339620685 92207253630 92218897578 :=
  .leaf slice bounds.1

end Direct300.S7920
