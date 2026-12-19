import Direct300.Schedule

namespace Direct300.S2512

def slice : Slice := ⟨9139598342, 9143066304, 29234804660, 29246449668, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216748 := by decide +kernel

def plan : Schedule 9139598342 9143066304 29234804660 29246449668 :=
  .leaf slice bounds.1

end Direct300.S2512
