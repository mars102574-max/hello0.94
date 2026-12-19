import Direct300.Schedule

namespace Direct300.S3234

def slice : Slice := ⟨11628711869, 11632140695, 37642501465, 37654146476, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214302 := by decide +kernel

def plan : Schedule 11628711869 11632140695 37642501465 37654146476 :=
  .leaf slice bounds.1

end Direct300.S3234
