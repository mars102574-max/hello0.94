import Direct300.Schedule

namespace Direct300.S7222

def slice : Slice := ⟨25030862152, 25034171776, 84079776941, 84091420892, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206852 := by decide +kernel

def plan : Schedule 25030862152 25034171776 84079776941 84091420892 :=
  .leaf slice bounds.1

end Direct300.S7222
