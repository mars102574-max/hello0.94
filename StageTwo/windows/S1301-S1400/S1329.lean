import Direct300.Schedule

namespace Direct300.S1329

def slice : Slice := ⟨4983219312, 4986789894, 15458758508, 15470403514, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 223162 := by decide +kernel

def plan : Schedule 4983219312 4986789894 15458758508 15470403514 :=
  .leaf slice bounds.1

end Direct300.S1329
