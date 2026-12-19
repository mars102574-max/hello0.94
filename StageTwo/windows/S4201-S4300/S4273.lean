import Direct300.Schedule

namespace Direct300.S4273

def slice : Slice := ⟨15168272488, 15171659146, 49741666264, 49753311273, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211667 := by decide +kernel

def plan : Schedule 15168272488 15171659146 49741666264 49753311273 :=
  .leaf slice bounds.1

end Direct300.S4273
