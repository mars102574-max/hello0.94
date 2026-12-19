import Direct300.Schedule

namespace Direct300.S7686

def slice : Slice := ⟨26564448840, 26567749584, 89482569468, 89494213414, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206297 := by decide +kernel

def plan : Schedule 26564448840 26567749584 89482569468 89494213414 :=
  .leaf slice bounds.1

end Direct300.S7686
