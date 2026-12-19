import Direct300.Schedule

namespace Direct300.S3444

def slice : Slice := ⟨12347749254, 12351168467, 40087953447, 40099598454, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213701 := by decide +kernel

def plan : Schedule 12347749254 12351168467 40087953447 40099598454 :=
  .leaf slice bounds.1

end Direct300.S3444
