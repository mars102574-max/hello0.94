import Direct300.Schedule

namespace Direct300.S3704

def slice : Slice := ⟨13235294349, 13238702509, 43115655898, 43127300908, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213010 := by decide +kernel

def plan : Schedule 13235294349 13238702509 43115655898 43127300908 :=
  .leaf slice bounds.1

end Direct300.S3704
