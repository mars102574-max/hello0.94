import Direct300.Schedule

namespace Direct300.S2993

def slice : Slice := ⟨10800944600, 10804385330, 34836054194, 34847699203, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215046 := by decide +kernel

def plan : Schedule 10800944600 10804385330 34836054194 34847699203 :=
  .leaf slice bounds.1

end Direct300.S2993
