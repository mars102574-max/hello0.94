import Direct300.Schedule

namespace Direct300.S7889

def slice : Slice := ⟨27234124259, 27237421301, 91846291196, 91857935147, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206066 := by decide +kernel

def plan : Schedule 27234124259 27237421301 91846291196 91857935147 :=
  .leaf slice bounds.1

end Direct300.S7889
