import Direct300.Schedule

namespace Direct300.S5206

def slice : Slice := ⟨18313635512, 18316992583, 60605574942, 60617218888, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 209817 := by decide +kernel

def plan : Schedule 18313635512 18316992583 60605574942 60617218888 :=
  .leaf slice bounds.1

end Direct300.S5206
