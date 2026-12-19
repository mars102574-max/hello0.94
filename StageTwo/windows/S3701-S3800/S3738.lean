import Direct300.Schedule

namespace Direct300.S3738

def slice : Slice := ⟨13351148924, 13354555701, 43511586217, 43523231227, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212924 := by decide +kernel

def plan : Schedule 13351148924 13354555701 43511586217 43523231227 :=
  .leaf slice bounds.1

end Direct300.S3738
