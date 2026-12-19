import Direct300.Schedule

namespace Direct300.S7195

def slice : Slice := ⟨24941494830, 24944804989, 83765390309, 83777034259, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206885 := by decide +kernel

def plan : Schedule 24941494830 24944804989 83765390309 83777034259 :=
  .leaf slice bounds.1

end Direct300.S7195
