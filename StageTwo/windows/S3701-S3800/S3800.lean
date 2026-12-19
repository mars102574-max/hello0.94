import Direct300.Schedule

namespace Direct300.S3800

def slice : Slice := ⟨13562293015, 13565697305, 44233576803, 44245221812, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212769 := by decide +kernel

def plan : Schedule 13562293015 13565697305 44233576803 44245221812 :=
  .leaf slice bounds.1

end Direct300.S3800
