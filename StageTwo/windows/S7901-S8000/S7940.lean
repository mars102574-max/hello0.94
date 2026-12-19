import Direct300.Schedule

namespace Direct300.S7940

def slice : Slice := ⟨27402250506, 27405546633, 92440132617, 92451776565, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206008 := by decide +kernel

def plan : Schedule 27402250506 27405546633 92440132617 92451776565 :=
  .leaf slice bounds.1

end Direct300.S7940
