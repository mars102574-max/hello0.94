import Direct300.Schedule

namespace Direct300.S5135

def slice : Slice := ⟨18075210877, 18078569969, 59778854532, 59790498483, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209944 := by decide +kernel

def plan : Schedule 18075210877 18078569969 59778854532 59790498483 :=
  .leaf slice bounds.1

end Direct300.S5135
