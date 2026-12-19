import Direct300.Schedule

namespace Direct300.S3485

def slice : Slice := ⟨12487900883, 12491318294, 40565398834, 40577043842, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213589 := by decide +kernel

def plan : Schedule 12487900883 12491318294 40565398834 40577043842 :=
  .leaf slice bounds.1

end Direct300.S3485
