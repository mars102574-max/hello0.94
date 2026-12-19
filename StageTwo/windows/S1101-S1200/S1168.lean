import Direct300.Schedule

namespace Direct300.S1168

def slice : Slice := ⟨4406755571, 4410343674, 13584251021, 13595882993, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 224257 := by decide +kernel

def plan : Schedule 4406755571 4410343674 13584251021 13595882993 :=
  .leaf slice bounds.1

end Direct300.S1168
