import Direct300.Schedule

namespace Direct300.S2302

def slice : Slice := ⟨8409900688, 8413382379, 26789352679, 26800997688, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217606 := by decide +kernel

def plan : Schedule 8409900688 8413382379 26789352679 26800997688 :=
  .leaf slice bounds.1

end Direct300.S2302
