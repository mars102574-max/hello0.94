import Direct300.Schedule

namespace Direct300.S3301

def slice : Slice := ⟨11858339208, 11861764894, 38422717100, 38434362106, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 214106 := by decide +kernel

def plan : Schedule 11858339208 11861764894 38422717100 38434362106 :=
  .leaf slice bounds.1

end Direct300.S3301
