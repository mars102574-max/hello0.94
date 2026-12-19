import Direct300.Schedule

namespace Direct300.S7856

def slice : Slice := ⟨27125311777, 27128609413, 91462040867, 91473684814, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206103 := by decide +kernel

def plan : Schedule 27125311777 27128609413 91462040867 91473684814 :=
  .leaf slice bounds.1

end Direct300.S7856
