import Direct300.Schedule

namespace Direct300.S7054

def slice : Slice := ⟨24474562026, 24477875018, 82123593441, 82135237392, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207062 := by decide +kernel

def plan : Schedule 24474562026 24477875018 82123593441 82135237392 :=
  .leaf slice bounds.1

end Direct300.S7054
