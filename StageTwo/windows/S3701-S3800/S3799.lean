import Direct300.Schedule

namespace Direct300.S3799

def slice : Slice := ⟨13558888685, 13562293015, 44221931793, 44233576803, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212771 := by decide +kernel

def plan : Schedule 13558888685 13562293015 44221931793 44233576803 :=
  .leaf slice bounds.1

end Direct300.S3799
