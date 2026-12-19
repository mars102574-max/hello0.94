import Direct300.Schedule

namespace Direct300.S7340

def slice : Slice := ⟨25421261859, 25424569167, 85453762972, 85465406922, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206707 := by decide +kernel

def plan : Schedule 25421261859 25424569167 85453762972 85465406922 :=
  .leaf slice bounds.1

end Direct300.S7340
