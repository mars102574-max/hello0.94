import Direct300.Schedule

namespace Direct300.S1574

def slice : Slice := ⟨5854509712, 5858052447, 18311785815, 18323430826, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221421 := by decide +kernel

def plan : Schedule 5854509712 5858052447 18311785815 18323430826 :=
  .leaf slice bounds.1

end Direct300.S1574
