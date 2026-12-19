import Direct300.Schedule

namespace Direct300.S3070

def slice : Slice := ⟨11065731412, 11069168228, 35732719922, 35744364930, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214801 := by decide +kernel

def plan : Schedule 11065731412 11069168228 35732719922 35744364930 :=
  .leaf slice bounds.1

end Direct300.S3070
