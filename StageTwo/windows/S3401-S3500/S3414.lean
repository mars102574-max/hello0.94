import Direct300.Schedule

namespace Direct300.S3414

def slice : Slice := ⟨12245152213, 12248572760, 39738603166, 39750248174, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213785 := by decide +kernel

def plan : Schedule 12245152213 12248572760 39738603166 39750248174 :=
  .leaf slice bounds.1

end Direct300.S3414
