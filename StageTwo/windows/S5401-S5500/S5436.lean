import Direct300.Schedule

namespace Direct300.S5436

def slice : Slice := ⟨19085030075, 19088380804, 63283683304, 63295327254, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209421 := by decide +kernel

def plan : Schedule 19085030075 19088380804 63283683304 63295327254 :=
  .leaf slice bounds.1

end Direct300.S5436
