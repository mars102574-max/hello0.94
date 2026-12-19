import Direct300.Schedule

namespace Direct300.S5750

def slice : Slice := ⟨20135861898, 20139204423, 66939883416, 66951527366, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208908 := by decide +kernel

def plan : Schedule 20135861898 20139204423 66939883416 66951527366 :=
  .leaf slice bounds.1

end Direct300.S5750
