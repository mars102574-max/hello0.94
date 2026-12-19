import Direct300.Schedule

namespace Direct300.S3502

def slice : Slice := ⟨12545990945, 12549407616, 40763363994, 40775009004, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213542 := by decide +kernel

def plan : Schedule 12545990945 12549407616 40763363994 40775009004 :=
  .leaf slice bounds.1

end Direct300.S3502
