import Direct300.Schedule

namespace Direct300.S3437

def slice : Slice := ⟨12323813520, 12327233044, 40006438380, 40018083391, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213721 := by decide +kernel

def plan : Schedule 12323813520 12327233044 40006438380 40018083391 :=
  .leaf slice bounds.1

end Direct300.S3437
