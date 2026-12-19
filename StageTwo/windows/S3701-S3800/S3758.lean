import Direct300.Schedule

namespace Direct300.S3758

def slice : Slice := ⟨13419276788, 13422682757, 43744486409, 43756131416, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212874 := by decide +kernel

def plan : Schedule 13419276788 13422682757 43744486409 43756131416 :=
  .leaf slice bounds.1

end Direct300.S3758
