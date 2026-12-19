import Direct300.Schedule

namespace Direct300.S7257

def slice : Slice := ⟨25146687212, 25149996144, 84487315173, 84498959121, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206809 := by decide +kernel

def plan : Schedule 25146687212 25149996144 84487315173 84498959121 :=
  .leaf slice bounds.1

end Direct300.S7257
