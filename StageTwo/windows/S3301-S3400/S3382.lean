import Direct300.Schedule

namespace Direct300.S3382

def slice : Slice := ⟨12135671046, 12139093030, 39365962860, 39377607873, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 213874 := by decide +kernel

def plan : Schedule 12135671046 12139093030 39365962860 39377607873 :=
  .leaf slice bounds.1

end Direct300.S3382
