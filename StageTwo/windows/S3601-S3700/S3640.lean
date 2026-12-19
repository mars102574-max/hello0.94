import Direct300.Schedule

namespace Direct300.S3640

def slice : Slice := ⟨13017086566, 13020497367, 42370375295, 42382020306, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213176 := by decide +kernel

def plan : Schedule 13017086566 13020497367 42370375295 42382020306 :=
  .leaf slice bounds.1

end Direct300.S3640
