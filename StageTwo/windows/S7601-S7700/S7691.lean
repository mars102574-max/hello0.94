import Direct300.Schedule

namespace Direct300.S7691

def slice : Slice := ⟨26580952379, 26584253031, 89540789214, 89552433162, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206291 := by decide +kernel

def plan : Schedule 26580952379 26584253031 89540789214 89552433162 :=
  .leaf slice bounds.1

end Direct300.S7691
