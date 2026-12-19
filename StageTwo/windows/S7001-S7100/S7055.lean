import Direct300.Schedule

namespace Direct300.S7055

def slice : Slice := ⟨24477875018, 24481187989, 82135237392, 82146881342, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207061 := by decide +kernel

def plan : Schedule 24477875018 24481187989 82135237392 82146881342 :=
  .leaf slice bounds.1

end Direct300.S7055
