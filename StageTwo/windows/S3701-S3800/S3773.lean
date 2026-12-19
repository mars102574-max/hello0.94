import Direct300.Schedule

namespace Direct300.S3773

def slice : Slice := ⟨13470362116, 13473767484, 43919161548, 43930806559, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212836 := by decide +kernel

def plan : Schedule 13470362116 13473767484 43919161548 43930806559 :=
  .leaf slice bounds.1

end Direct300.S3773
