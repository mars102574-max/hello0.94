import Direct300.Schedule

namespace Direct300.S3363

def slice : Slice := ⟨12070644769, 12074067612, 39144707684, 39156352692, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213928 := by decide +kernel

def plan : Schedule 12070644769 12074067612 39144707684 39156352692 :=
  .leaf slice bounds.1

end Direct300.S3363
