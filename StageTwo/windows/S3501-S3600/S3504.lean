import Direct300.Schedule

namespace Direct300.S3504

def slice : Slice := ⟨12552824243, 12556240827, 40786654012, 40798299022, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213537 := by decide +kernel

def plan : Schedule 12552824243 12556240827 40786654012 40798299022 :=
  .leaf slice bounds.1

end Direct300.S3504
