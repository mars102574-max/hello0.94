import Direct300.Schedule

namespace Direct300.S3079

def slice : Slice := ⟨11096660958, 11100097324, 35837525006, 35849170016, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214773 := by decide +kernel

def plan : Schedule 11096660958 11100097324 35837525006 35849170016 :=
  .leaf slice bounds.1

end Direct300.S3079
