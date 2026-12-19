import Direct300.Schedule

namespace Direct300.S3610

def slice : Slice := ⟨12914743120, 12918155176, 42021025012, 42032670022, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213254 := by decide +kernel

def plan : Schedule 12914743120 12918155176 42021025012 42032670022 :=
  .leaf slice bounds.1

end Direct300.S3610
