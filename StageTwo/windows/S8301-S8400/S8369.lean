import Direct300.Schedule

namespace Direct300.S8369

def slice : Slice := ⟨28814680545, 28817969227, 97435386909, 97447030862, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 205543 := by decide +kernel

def plan : Schedule 28814680545 28817969227 97435386909 97447030862 :=
  .leaf slice bounds.1

end Direct300.S8369
