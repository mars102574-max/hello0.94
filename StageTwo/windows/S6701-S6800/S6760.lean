import Direct300.Schedule

namespace Direct300.S6760

def slice : Slice := ⟨23499648345, 23502967445, 78700272317, 78711916265, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207444 := by decide +kernel

def plan : Schedule 23499648345 23502967445 78700272317 78711916265 :=
  .leaf slice bounds.1

end Direct300.S6760
