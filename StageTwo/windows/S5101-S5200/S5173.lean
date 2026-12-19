import Direct300.Schedule

namespace Direct300.S5173

def slice : Slice := ⟨18202836262, 18206194269, 60221324610, 60232968560, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209876 := by decide +kernel

def plan : Schedule 18202836262 18206194269 60221324610 60232968560 :=
  .leaf slice bounds.1

end Direct300.S5173
