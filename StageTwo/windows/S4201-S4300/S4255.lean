import Direct300.Schedule

namespace Direct300.S4255

def slice : Slice := ⟨15107306649, 15110693939, 49532056092, 49543701104, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211706 := by decide +kernel

def plan : Schedule 15107306649 15110693939 49532056092 49543701104 :=
  .leaf slice bounds.1

end Direct300.S4255
