import Direct300.Schedule

namespace Direct300.S7392

def slice : Slice := ⟨25593216150, 25596522451, 86059248342, 86070892292, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206644 := by decide +kernel

def plan : Schedule 25593216150 25596522451 86059248342 86070892292 :=
  .leaf slice bounds.1

end Direct300.S7392
