import Direct300.Schedule

namespace Direct300.S5052

def slice : Slice := ⟨17796305779, 17799667271, 58812406730, 58824050682, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210094 := by decide +kernel

def plan : Schedule 17796305779 17799667271 58812406730 58824050682 :=
  .leaf slice bounds.1

end Direct300.S5052
