import Direct300.Schedule

namespace Direct300.S3212

def slice : Slice := ⟨11553265694, 11556695566, 37386311259, 37397956270, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214367 := by decide +kernel

def plan : Schedule 11553265694 11556695566 37386311259 37397956270 :=
  .leaf slice bounds.1

end Direct300.S3212
