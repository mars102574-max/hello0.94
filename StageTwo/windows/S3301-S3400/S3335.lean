import Direct300.Schedule

namespace Direct300.S3335

def slice : Slice := ⟨11974786664, 11978210784, 38818647421, 38830292428, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214008 := by decide +kernel

def plan : Schedule 11974786664 11978210784 38818647421 38830292428 :=
  .leaf slice bounds.1

end Direct300.S3335
