import Direct300.Schedule

namespace Direct300.S2540

def slice : Slice := ⟨9236677818, 9240144045, 29560864924, 29572509933, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216640 := by decide +kernel

def plan : Schedule 9236677818 9240144045 29560864924 29572509933 :=
  .leaf slice bounds.1

end Direct300.S2540
