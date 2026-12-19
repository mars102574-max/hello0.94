import Direct300.Schedule

namespace Direct300.S5034

def slice : Slice := ⟨17735793940, 17739155957, 58602815642, 58614459590, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210127 := by decide +kernel

def plan : Schedule 17735793940 17739155957 58602815642 58614459590 :=
  .leaf slice bounds.1

end Direct300.S5034
