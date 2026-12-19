import Direct300.Schedule

namespace Direct300.S1162

def slice : Slice := ⟨4385223941, 4388812905, 13514459206, 13526091174, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 224311 := by decide +kernel

def plan : Schedule 4385223941 4388812905 13514459206 13526091174 :=
  .leaf slice bounds.1

end Direct300.S1162
