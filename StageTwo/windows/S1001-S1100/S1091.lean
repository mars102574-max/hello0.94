import Direct300.Schedule

namespace Direct300.S1091

def slice : Slice := ⟨4130030385, 4133629943, 12688589362, 12700221331, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224973 := by decide +kernel

def plan : Schedule 4130030385 4133629943 12688589362 12700221331 :=
  .leaf slice bounds.1

end Direct300.S1091
