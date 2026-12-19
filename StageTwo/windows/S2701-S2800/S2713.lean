import Direct300.Schedule

namespace Direct300.S2713

def slice : Slice := ⟨9835440289, 9838896235, 31575451554, 31587096564, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215997 := by decide +kernel

def plan : Schedule 9835440289 9838896235 31575451554 31587096564 :=
  .leaf slice bounds.1

end Direct300.S2713
