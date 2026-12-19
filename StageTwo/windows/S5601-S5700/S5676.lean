import Direct300.Schedule

namespace Direct300.S5676

def slice : Slice := ⟨19888444407, 19891788821, 66078231160, 66089875111, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209026 := by decide +kernel

def plan : Schedule 19888444407 19891788821 66078231160 66089875111 :=
  .leaf slice bounds.1

end Direct300.S5676
