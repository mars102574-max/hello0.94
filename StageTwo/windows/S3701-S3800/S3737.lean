import Direct300.Schedule

namespace Direct300.S3737

def slice : Slice := ⟨13347742107, 13351148924, 43499941209, 43511586217, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212927 := by decide +kernel

def plan : Schedule 13347742107 13351148924 43499941209 43511586217 :=
  .leaf slice bounds.1

end Direct300.S3737
