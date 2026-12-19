import Direct300.Schedule

namespace Direct300.S3611

def slice : Slice := ⟨12918155176, 12921567190, 42032670022, 42044315032, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213251 := by decide +kernel

def plan : Schedule 12918155176 12921567190 42032670022 42044315032 :=
  .leaf slice bounds.1

end Direct300.S3611
