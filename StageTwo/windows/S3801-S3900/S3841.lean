import Direct300.Schedule

namespace Direct300.S3841

def slice : Slice := ⟨13701836436, 13705239106, 44711022188, 44722667198, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212667 := by decide +kernel

def plan : Schedule 13701836436 13705239106 44711022188 44722667198 :=
  .leaf slice bounds.1

end Direct300.S3841
