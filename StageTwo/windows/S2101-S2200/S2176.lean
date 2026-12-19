import Direct300.Schedule

namespace Direct300.S2176

def slice : Slice := ⟨7970647697, 7974138297, 25322081490, 25333726503, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 218163 := by decide +kernel

def plan : Schedule 7970647697 7974138297 25322081490 25333726503 :=
  .leaf slice bounds.1

end Direct300.S2176
