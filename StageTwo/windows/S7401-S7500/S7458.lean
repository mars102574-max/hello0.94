import Direct300.Schedule

namespace Direct300.S7458

def slice : Slice := ⟨25811390712, 25814695744, 86827749003, 86839392951, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206565 := by decide +kernel

def plan : Schedule 25811390712 25814695744 86827749003 86839392951 :=
  .leaf slice bounds.1

end Direct300.S7458
