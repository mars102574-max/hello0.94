import Direct300.Schedule

namespace Direct300.S7918

def slice : Slice := ⟨27329731175, 27333027696, 92183965729, 92195609677, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206033 := by decide +kernel

def plan : Schedule 27329731175 27333027696 92183965729 92195609677 :=
  .leaf slice bounds.1

end Direct300.S7918
