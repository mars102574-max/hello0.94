import Direct300.Schedule

namespace Direct300.S2177

def slice : Slice := ⟨7974138297, 7977628823, 25333726503, 25345371511, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218158 := by decide +kernel

def plan : Schedule 7974138297 7977628823 25333726503 25345371511 :=
  .leaf slice bounds.1

end Direct300.S2177
