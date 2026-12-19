import Direct300.Schedule

namespace Direct300.S8389

def slice : Slice := ⟨28880450968, 28883739313, 97668265898, 97679909850, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205522 := by decide +kernel

def plan : Schedule 28880450968 28883739313 97668265898 97679909850 :=
  .leaf slice bounds.1

end Direct300.S8389
