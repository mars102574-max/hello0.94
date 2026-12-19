import Direct300.Schedule

namespace Direct300.S8686

def slice : Slice := ⟨29856358824, 29859642264, 101126518875, 101138162824, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205215 := by decide +kernel

def plan : Schedule 29856358824 29859642264 101126518875 101138162824 :=
  .leaf slice bounds.1

end Direct300.S8686
