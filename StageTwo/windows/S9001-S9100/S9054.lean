import Direct300.Schedule

namespace Direct300.S9054

def slice : Slice := ⟨31063586856, 31066864465, 105411492256, 105423136202, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 204851 := by decide +kernel

def plan : Schedule 31063586856 31066864465 105411492256 105423136202 :=
  .leaf slice bounds.1

end Direct300.S9054
