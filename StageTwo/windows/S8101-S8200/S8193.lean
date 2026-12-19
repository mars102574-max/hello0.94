import Direct300.Schedule

namespace Direct300.S8193

def slice : Slice := ⟨28235607829, 28238899514, 95386051817, 95397695766, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205731 := by decide +kernel

def plan : Schedule 28235607829 28238899514 95386051817 95397695766 :=
  .leaf slice bounds.1

end Direct300.S8193
