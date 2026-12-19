import Direct300.Schedule

namespace Direct300.S3517

def slice : Slice := ⟨12597236452, 12600652472, 40938039136, 40949684143, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213502 := by decide +kernel

def plan : Schedule 12597236452 12600652472 40938039136 40949684143 :=
  .leaf slice bounds.1

end Direct300.S3517
