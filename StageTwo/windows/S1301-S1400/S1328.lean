import Direct300.Schedule

namespace Direct300.S1328

def slice : Slice := ⟨4979648604, 4983219312, 15447113496, 15458758508, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 223170 := by decide +kernel

def plan : Schedule 4979648604 4983219312 15447113496 15458758508 :=
  .leaf slice bounds.1

end Direct300.S1328
