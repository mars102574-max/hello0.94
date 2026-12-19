import Direct300.Schedule

namespace Direct300.S6705

def slice : Slice := ⟨23317064965, 23320385240, 78059855101, 78071499050, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207518 := by decide +kernel

def plan : Schedule 23317064965 23320385240 78059855101 78071499050 :=
  .leaf slice bounds.1

end Direct300.S6705
