import Direct300.Schedule

namespace Direct300.S7646

def slice : Slice := ⟨26432403843, 26435705331, 89016811489, 89028455442, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206343 := by decide +kernel

def plan : Schedule 26432403843 26435705331 89016811489 89028455442 :=
  .leaf slice bounds.1

end Direct300.S7646
