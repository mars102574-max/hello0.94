import Direct300.Schedule

namespace Direct300.S1199

def slice : Slice := ⟨4517940786, 4521528524, 13944907278, 13956552290, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 224234 := by decide +kernel

def plan : Schedule 4517940786 4521528524 13944907278 13956552290 :=
  .leaf slice bounds.1

end Direct300.S1199
