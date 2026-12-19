import Direct300.Schedule

namespace Direct300.S3750

def slice : Slice := ⟨13392027579, 13395433871, 43651326331, 43662971340, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212894 := by decide +kernel

def plan : Schedule 13392027579 13395433871 43651326331 43662971340 :=
  .leaf slice bounds.1

end Direct300.S3750
