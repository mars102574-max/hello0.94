import Direct300.Schedule

namespace Direct300.S3926

def slice : Slice := ⟨13990924193, 13994323562, 45700847993, 45712493001, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212461 := by decide +kernel

def plan : Schedule 13990924193 13994323562 45700847993 45712493001 :=
  .leaf slice bounds.1

end Direct300.S3926
