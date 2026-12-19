import Direct300.Schedule

namespace Direct300.S8449

def slice : Slice := ⟨29077721917, 29081009256, 98366902863, 98378546814, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205459 := by decide +kernel

def plan : Schedule 29077721917 29081009256 98366902863 98378546814 :=
  .leaf slice bounds.1

end Direct300.S8449
