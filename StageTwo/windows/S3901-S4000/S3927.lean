import Direct300.Schedule

namespace Direct300.S3927

def slice : Slice := ⟨13994323562, 13997722893, 45712493001, 45724138010, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212459 := by decide +kernel

def plan : Schedule 13994323562 13997722893 45712493001 45724138010 :=
  .leaf slice bounds.1

end Direct300.S3927
