import Direct300.Schedule

namespace Direct300.S8902

def slice : Slice := ⟨30565208933, 30568488919, 103641611944, 103653255891, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205000 := by decide +kernel

def plan : Schedule 30565208933 30568488919 103641611944 103653255891 :=
  .leaf slice bounds.1

end Direct300.S8902
