import Direct300.Schedule

namespace Direct300.S7173

def slice : Slice := ⟨24868666300, 24871976897, 83509223421, 83520867371, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206913 := by decide +kernel

def plan : Schedule 24868666300 24871976897 83509223421 83520867371 :=
  .leaf slice bounds.1

end Direct300.S7173
