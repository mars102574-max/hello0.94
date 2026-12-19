import Direct300.Schedule

namespace Direct300.S3875

def slice : Slice := ⟨13817505232, 13820906573, 45106952508, 45118597521, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 212584 := by decide +kernel

def plan : Schedule 13817505232 13820906573 45106952508 45118597521 :=
  .leaf slice bounds.1

end Direct300.S3875
