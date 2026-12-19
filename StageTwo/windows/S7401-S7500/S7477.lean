import Direct300.Schedule

namespace Direct300.S7477

def slice : Slice := ⟨25874183067, 25877487737, 87048984042, 87060627990, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206542 := by decide +kernel

def plan : Schedule 25874183067 25877487737 87048984042 87060627990 :=
  .leaf slice bounds.1

end Direct300.S7477
