import Direct300.Schedule

namespace Direct300.S0163

def slice : Slice := ⟨677897061, 681853363, 1887722988, 1899371502, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 247269 := by decide +kernel

def plan : Schedule 677897061 681853363 1887722988 1899371502 :=
  .leaf slice bounds.1

end Direct300.S0163
