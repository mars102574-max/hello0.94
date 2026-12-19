import Direct300.Schedule

namespace Direct300.S5680

def slice : Slice := ⟨19901821907, 19905166218, 66124806958, 66136450908, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209020 := by decide +kernel

def plan : Schedule 19901821907 19905166218 66124806958 66136450908 :=
  .leaf slice bounds.1

end Direct300.S5680
