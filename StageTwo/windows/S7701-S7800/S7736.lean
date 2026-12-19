import Direct300.Schedule

namespace Direct300.S7736

def slice : Slice := ⟨26729463471, 26732763294, 90064766937, 90076410888, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206239 := by decide +kernel

def plan : Schedule 26729463471 26732763294 90064766937 90076410888 :=
  .leaf slice bounds.1

end Direct300.S7736
