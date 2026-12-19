import Direct300.Schedule

namespace Direct300.S3175

def slice : Slice := ⟨11426326755, 11429758404, 36955445910, 36967090921, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214479 := by decide +kernel

def plan : Schedule 11426326755 11429758404 36955445910 36967090921 :=
  .leaf slice bounds.1

end Direct300.S3175
