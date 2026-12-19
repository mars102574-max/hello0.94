import Direct300.Schedule

namespace Direct300.S2478

def slice : Slice := ⟨9021650322, 9025120420, 28838874339, 28850519347, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216882 := by decide +kernel

def plan : Schedule 9021650322 9025120420 28838874339 28850519347 :=
  .leaf slice bounds.1

end Direct300.S2478
