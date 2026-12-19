import Direct300.Schedule

namespace Direct300.S5049

def slice : Slice := ⟨17786221130, 17789582709, 58777474882, 58789118833, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210099 := by decide +kernel

def plan : Schedule 17786221130 17789582709 58777474882 58789118833 :=
  .leaf slice bounds.1

end Direct300.S5049
