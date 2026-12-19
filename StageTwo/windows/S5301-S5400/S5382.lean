import Direct300.Schedule

namespace Direct300.S5382

def slice : Slice := ⟨18904050559, 18907402751, 62654910035, 62666553986, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209512 := by decide +kernel

def plan : Schedule 18904050559 18907402751 62654910035 62666553986 :=
  .leaf slice bounds.1

end Direct300.S5382
