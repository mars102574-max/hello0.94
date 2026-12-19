import Direct300.Schedule

namespace Direct300.S3505

def slice : Slice := ⟨12556240827, 12559657367, 40798299022, 40809944030, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213534 := by decide +kernel

def plan : Schedule 12556240827 12559657367 40798299022 40809944030 :=
  .leaf slice bounds.1

end Direct300.S3505
