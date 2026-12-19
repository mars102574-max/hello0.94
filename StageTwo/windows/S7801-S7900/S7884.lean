import Direct300.Schedule

namespace Direct300.S7884

def slice : Slice := ⟨27217638781, 27220935912, 91788071451, 91799715398, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206071 := by decide +kernel

def plan : Schedule 27217638781 27220935912 91788071451 91799715398 :=
  .leaf slice bounds.1

end Direct300.S7884
