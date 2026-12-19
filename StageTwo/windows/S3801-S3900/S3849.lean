import Direct300.Schedule

namespace Direct300.S3849

def slice : Slice := ⟨13729056695, 13732459050, 44804182268, 44815827274, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 212648 := by decide +kernel

def plan : Schedule 13729056695 13732459050 44804182268 44815827274 :=
  .leaf slice bounds.1

end Direct300.S3849
