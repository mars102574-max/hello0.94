import Direct300.Schedule

namespace Direct300.S3941

def slice : Slice := ⟨14041910710, 14045309506, 45875523131, 45887168144, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 212425 := by decide +kernel

def plan : Schedule 14041910710 14045309506 45875523131 45887168144 :=
  .leaf slice bounds.1

end Direct300.S3941
