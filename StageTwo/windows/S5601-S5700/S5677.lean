import Direct300.Schedule

namespace Direct300.S5677

def slice : Slice := ⟨19891788821, 19895133209, 66089875111, 66101519062, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209025 := by decide +kernel

def plan : Schedule 19891788821 19895133209 66089875111 66101519062 :=
  .leaf slice bounds.1

end Direct300.S5677
