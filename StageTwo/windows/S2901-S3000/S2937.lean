import Direct300.Schedule

namespace Direct300.S2937

def slice : Slice := ⟨10608180892, 10611624538, 34183933667, 34195578677, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215228 := by decide +kernel

def plan : Schedule 10608180892 10611624538 34183933667 34195578677 :=
  .leaf slice bounds.1

end Direct300.S2937
