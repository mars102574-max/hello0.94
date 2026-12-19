import Direct300.Schedule

namespace Direct300.S1653

def slice : Slice := ⟨6134071663, 6137606417, 19231741559, 19243386571, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 220923 := by decide +kernel

def plan : Schedule 6134071663 6137606417 19231741559 19243386571 :=
  .leaf slice bounds.1

end Direct300.S1653
