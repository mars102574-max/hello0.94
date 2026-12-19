import Direct300.Schedule

namespace Direct300.S3049

def slice : Slice := ⟨10993546655, 10996984528, 35488174723, 35499819732, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214868 := by decide +kernel

def plan : Schedule 10993546655 10996984528 35488174723 35499819732 :=
  .leaf slice bounds.1

end Direct300.S3049
