import Direct300.Schedule

namespace Direct300.S5108

def slice : Slice := ⟨17984504551, 17987864419, 59464467899, 59476111850, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209992 := by decide +kernel

def plan : Schedule 17984504551 17987864419 59464467899 59476111850 :=
  .leaf slice bounds.1

end Direct300.S5108
