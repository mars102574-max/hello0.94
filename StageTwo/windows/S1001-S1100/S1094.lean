import Direct300.Schedule

namespace Direct300.S1094

def slice : Slice := ⟨4140828596, 4144427692, 12723485269, 12735117241, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 224944 := by decide +kernel

def plan : Schedule 4140828596 4144427692 12723485269 12735117241 :=
  .leaf slice bounds.1

end Direct300.S1094
