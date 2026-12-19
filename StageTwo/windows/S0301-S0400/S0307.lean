import Direct300.Schedule

namespace Direct300.S0307

def slice : Slice := ⟨1238113291, 1241948977, 3566436997, 3578097264, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 239731 := by decide +kernel

def plan : Schedule 1238113291 1241948977 3566436997 3578097264 :=
  .leaf slice bounds.1

end Direct300.S0307
