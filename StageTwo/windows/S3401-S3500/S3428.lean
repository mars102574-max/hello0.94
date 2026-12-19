import Direct300.Schedule

namespace Direct300.S3428

def slice : Slice := ⟨12293035812, 12296455735, 39901633297, 39913278306, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213746 := by decide +kernel

def plan : Schedule 12293035812 12296455735 39901633297 39913278306 :=
  .leaf slice bounds.1

end Direct300.S3428
