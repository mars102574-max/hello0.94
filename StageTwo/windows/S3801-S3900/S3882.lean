import Direct300.Schedule

namespace Direct300.S3882

def slice : Slice := ⟨13841313797, 13844714865, 45188467577, 45200112587, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212567 := by decide +kernel

def plan : Schedule 13841313797 13844714865 45188467577 45200112587 :=
  .leaf slice bounds.1

end Direct300.S3882
