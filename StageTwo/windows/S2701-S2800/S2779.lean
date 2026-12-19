import Direct300.Schedule

namespace Direct300.S2779

def slice : Slice := ⟨10063410766, 10066862976, 32344022177, 32355667186, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215764 := by decide +kernel

def plan : Schedule 10063410766 10066862976 32344022177 32355667186 :=
  .leaf slice bounds.1

end Direct300.S2779
