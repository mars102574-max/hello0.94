import Direct300.Schedule

namespace Direct300.S3732

def slice : Slice := ⟨13330707413, 13334114433, 43441716163, 43453361173, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212939 := by decide +kernel

def plan : Schedule 13330707413 13334114433 43441716163 43453361173 :=
  .leaf slice bounds.1

end Direct300.S3732
