import Direct300.Schedule

namespace Direct300.S8975

def slice : Slice := ⟨30804606579, 30807885418, 104491620251, 104503264199, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204928 := by decide +kernel

def plan : Schedule 30804606579 30807885418 104491620251 104503264199 :=
  .leaf slice bounds.1

end Direct300.S8975
