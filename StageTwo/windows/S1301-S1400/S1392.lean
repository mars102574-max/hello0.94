import Direct300.Schedule

namespace Direct300.S1392

def slice : Slice := ⟨5207926357, 5211489274, 16192394100, 16204039109, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222683 := by decide +kernel

def plan : Schedule 5207926357 5211489274 16192394100 16204039109 :=
  .leaf slice bounds.1

end Direct300.S1392
