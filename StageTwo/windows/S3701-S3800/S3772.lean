import Direct300.Schedule

namespace Direct300.S3772

def slice : Slice := ⟨13466956708, 13470362116, 43907516537, 43919161548, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212838 := by decide +kernel

def plan : Schedule 13466956708 13470362116 43907516537 43919161548 :=
  .leaf slice bounds.1

end Direct300.S3772
