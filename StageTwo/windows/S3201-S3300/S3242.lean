import Direct300.Schedule

namespace Direct300.S3242

def slice : Slice := ⟨11656141148, 11659569595, 37735661544, 37747306552, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214278 := by decide +kernel

def plan : Schedule 11656141148 11659569595 37735661544 37747306552 :=
  .leaf slice bounds.1

end Direct300.S3242
