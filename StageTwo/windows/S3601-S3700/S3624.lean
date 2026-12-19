import Direct300.Schedule

namespace Direct300.S3624

def slice : Slice := ⟨12962508082, 12965919551, 42184055142, 42195700153, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213217 := by decide +kernel

def plan : Schedule 12962508082 12965919551 42184055142 42195700153 :=
  .leaf slice bounds.1

end Direct300.S3624
