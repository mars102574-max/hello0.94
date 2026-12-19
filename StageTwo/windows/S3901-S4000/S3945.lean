import Direct300.Schedule

namespace Direct300.S3945

def slice : Slice := ⟨14055505662, 14058904304, 45922103172, 45933748180, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212416 := by decide +kernel

def plan : Schedule 14055505662 14058904304 45922103172 45933748180 :=
  .leaf slice bounds.1

end Direct300.S3945
