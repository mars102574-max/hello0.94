import Direct300.Schedule

namespace Direct300.S2977

def slice : Slice := ⟨10745885894, 10749327451, 34649734043, 34661379051, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215098 := by decide +kernel

def plan : Schedule 10745885894 10749327451 34649734043 34661379051 :=
  .leaf slice bounds.1

end Direct300.S2977
