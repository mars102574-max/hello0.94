import Direct300.Schedule

namespace Direct300.S1294

def slice : Slice := ⟨4858169510, 4861744525, 15051183177, 15062828186, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223439 := by decide +kernel

def plan : Schedule 4858169510 4861744525 15051183177 15062828186 :=
  .leaf slice bounds.1

end Direct300.S1294
