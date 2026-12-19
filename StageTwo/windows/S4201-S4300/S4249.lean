import Direct300.Schedule

namespace Direct300.S4249

def slice : Slice := ⟨15086982174, 15090369675, 49462186035, 49473831047, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211719 := by decide +kernel

def plan : Schedule 15086982174 15090369675 49462186035 49473831047 :=
  .leaf slice bounds.1

end Direct300.S4249
