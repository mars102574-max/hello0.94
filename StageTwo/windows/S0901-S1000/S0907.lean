import Direct300.Schedule

namespace Direct300.S0907

def slice : Slice := ⟨3464905400, 3468536345, 10548306950, 10559938922, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 226935 := by decide +kernel

def plan : Schedule 3464905400 3468536345 10548306950 10559938922 :=
  .leaf slice bounds.1

end Direct300.S0907
