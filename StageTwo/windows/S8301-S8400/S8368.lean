import Direct300.Schedule

namespace Direct300.S8368

def slice : Slice := ⟨28811391847, 28814680545, 97423742961, 97435386909, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205544 := by decide +kernel

def plan : Schedule 28811391847 28814680545 97423742961 97435386909 :=
  .leaf slice bounds.1

end Direct300.S8368
