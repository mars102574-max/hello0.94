import Direct300.Schedule

namespace Direct300.S1030

def slice : Slice := ⟨3910159117, 3913768396, 11979039214, 11990671185, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 225580 := by decide +kernel

def plan : Schedule 3910159117 3913768396 11979039214 11990671185 :=
  .leaf slice bounds.1

end Direct300.S1030
