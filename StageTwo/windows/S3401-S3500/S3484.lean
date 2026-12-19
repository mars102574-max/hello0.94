import Direct300.Schedule

namespace Direct300.S3484

def slice : Slice := ⟨12484483428, 12487900883, 40553753825, 40565398834, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213591 := by decide +kernel

def plan : Schedule 12484483428 12487900883 40553753825 40565398834 :=
  .leaf slice bounds.1

end Direct300.S3484
