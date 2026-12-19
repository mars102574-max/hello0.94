import Direct300.Schedule

namespace Direct300.S3438

def slice : Slice := ⟨12327233044, 12330652523, 40018083391, 40029728401, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213718 := by decide +kernel

def plan : Schedule 12327233044 12330652523 40018083391 40029728401 :=
  .leaf slice bounds.1

end Direct300.S3438
