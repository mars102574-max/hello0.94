import Direct300.Schedule

namespace Direct300.S9055

def slice : Slice := ⟨31066864465, 31070142059, 105423136202, 105434780151, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204850 := by decide +kernel

def plan : Schedule 31066864465 31070142059 105423136202 105434780151 :=
  .leaf slice bounds.1

end Direct300.S9055
