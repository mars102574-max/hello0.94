import Direct300.Schedule

namespace Direct300.S5592

def slice : Slice := ⟨19607421401, 19610767991, 65100139413, 65111783361, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209162 := by decide +kernel

def plan : Schedule 19607421401 19610767991 65100139413 65111783361 :=
  .leaf slice bounds.1

end Direct300.S5592
