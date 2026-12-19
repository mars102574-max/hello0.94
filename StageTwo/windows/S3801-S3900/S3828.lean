import Direct300.Schedule

namespace Direct300.S3828

def slice : Slice := ⟨13657598150, 13661001332, 44559637066, 44571282079, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 212699 := by decide +kernel

def plan : Schedule 13657598150 13661001332 44559637066 44571282079 :=
  .leaf slice bounds.1

end Direct300.S3828
