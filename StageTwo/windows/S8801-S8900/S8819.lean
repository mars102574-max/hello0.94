import Direct300.Schedule

namespace Direct300.S8819

def slice : Slice := ⟨30292914886, 30296196188, 102675164145, 102686808092, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205082 := by decide +kernel

def plan : Schedule 30292914886 30296196188 102675164145 102686808092 :=
  .leaf slice bounds.1

end Direct300.S8819
