import Direct300.Schedule

namespace Direct300.S3136

def slice : Slice := ⟨11292454596, 11295888142, 36501290542, 36512935552, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214597 := by decide +kernel

def plan : Schedule 11292454596 11295888142 36501290542 36512935552 :=
  .leaf slice bounds.1

end Direct300.S3136
