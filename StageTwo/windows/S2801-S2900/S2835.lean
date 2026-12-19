import Direct300.Schedule

namespace Direct300.S2835

def slice : Slice := ⟨10256649117, 10260098232, 32996142706, 33007787714, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215570 := by decide +kernel

def plan : Schedule 10256649117 10260098232 32996142706 33007787714 :=
  .leaf slice bounds.1

end Direct300.S2835
