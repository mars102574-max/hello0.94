import Direct300.Schedule

namespace Direct300.S7121

def slice : Slice := ⟨24696487711, 24699799349, 82903738053, 82915382002, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206978 := by decide +kernel

def plan : Schedule 24696487711 24699799349 82903738053 82915382002 :=
  .leaf slice bounds.1

end Direct300.S7121
