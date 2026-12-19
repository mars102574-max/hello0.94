import Direct300.Schedule

namespace Direct300.S3878

def slice : Slice := ⟨13827709136, 13831110360, 45141887538, 45153532550, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212577 := by decide +kernel

def plan : Schedule 13827709136 13831110360 45141887538 45153532550 :=
  .leaf slice bounds.1

end Direct300.S3878
