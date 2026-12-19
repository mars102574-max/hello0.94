import Direct300.Schedule

namespace Direct300.S3780

def slice : Slice := ⟨13494198849, 13497603936, 44000676616, 44012321624, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212818 := by decide +kernel

def plan : Schedule 13494198849 13497603936 44000676616 44012321624 :=
  .leaf slice bounds.1

end Direct300.S3780
