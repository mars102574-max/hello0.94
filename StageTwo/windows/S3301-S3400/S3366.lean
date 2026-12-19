import Direct300.Schedule

namespace Direct300.S3366

def slice : Slice := ⟨12080913163, 12084335870, 39179642711, 39191287720, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213920 := by decide +kernel

def plan : Schedule 12080913163 12084335870 39179642711 39191287720 :=
  .leaf slice bounds.1

end Direct300.S3366
