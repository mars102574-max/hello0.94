import Direct300.Schedule

namespace Direct300.S3940

def slice : Slice := ⟨14038511877, 14041910710, 45863878122, 45875523131, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212428 := by decide +kernel

def plan : Schedule 14038511877 14041910710 45863878122 45875523131 :=
  .leaf slice bounds.1

end Direct300.S3940
