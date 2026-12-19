import Direct300.Schedule

namespace Direct300.S3827

def slice : Slice := ⟨13654194929, 13657598150, 44547992057, 44559637066, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212702 := by decide +kernel

def plan : Schedule 13654194929 13657598150 44547992057 44559637066 :=
  .leaf slice bounds.1

end Direct300.S3827
